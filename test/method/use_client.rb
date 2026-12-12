# frozen_string_literal: true

require_relative "../../script/use_client"
require_relative "diagnostics"

# The fixture supplies an object of the selected class or nil. Deleting
# a signature by itself would not change an existing Ruby object.
def runtime(example, state)
  providers = if example == :alias_last
                "Lib::Other.new"
              elsif state == :both
                "Lib::Gone.new"
              elsif example == :same
                "Gone.new(7), Gone.new(11)"
              else
                'Gone.new("seven")'
              end
  <<~RUBY_SOURCE
    require "json"
    require_relative "client"
    class Gone
      def initialize(value)
        @value = value
      end
      def size = @value
    end
    module Lib
      class Other
        def size = 19
      end
      #{"class Gone; def size = 7; end" if state == :both}
    end
    Kept = Struct.new(:value)
    inputs = [#{providers}, nil]
    values = inputs.map { |v| Consumer.new.read(Kept.new(v)) }
    uses = values.map do |value|
      value&.bit_length
    rescue NoMethodError => error
      raise unless error.name == :bit_length && error.receiver.equal?(value)
      "missing bit_length"
    end
    puts JSON.generate([inputs.compact.map { _1.class.name }.uniq, values, uses])
  RUBY_SOURCE
end

def replay(example, state, row)
  Dir.mktmpdir do |dir|
    Dir.mkdir("#{dir}/sig")
    File.write("#{dir}/sig/probe.rbs", UseClient.fixture(example, state))
    File.write("#{dir}/client.rb", UseClient::CLIENT)
    File.write("#{dir}/Steepfile", "target :app do\n  signature 'sig'\n  check 'client.rb'\nend\n")
    steep = typecheck("Steep", dir, Gem.ruby, Gem.bin_path("steep", "steep", "2.1.0"), "check", "-j1")
    scarp = typecheck("Scarp", dir, Scarp.command_env, Scarp.executable, "check", "--jobs=1")
    expected = { read: 2, wide: 5, strict: 8 }.filter_map do |key, line|
      ["client.rb", line, "Ruby::MethodBodyTypeMismatch"] unless row[:decisions][key][:included]
    end
    raise [example, state, expected, steep, scarp].inspect unless steep.sort == expected && scarp.sort == expected

    File.write("#{dir}/provider.rb", runtime(example, state))
    output, err, status = Open3.capture3(Gem.ruby, "provider.rb", chdir: dir)
    abort err unless status.success?
    owners, values, uses = JSON.parse(output)
    raise "wrong Ruby provider" unless owners == [row[:target].delete_prefix("::")]
    expected = { "::Lib::Gone" => [7], "::Lib::Other" => [19],
                 "::Gone" => example == :same ? [7, 11] : ["seven"] }.fetch(row[:target])
    raise values.inspect unless values == expected + [nil]
    lengths = expected.map { _1.is_a?(Integer) ? _1.bit_length : "missing bit_length" }
    raise uses.inspect unless uses == lengths + [nil]
  end
end

rows = UseClient.rows
Dir.mktmpdir do |dir|
  path = File.join(dir, "UseClientReplay.lean")
  File.write(path, UseClient.lean(rows))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end

rows.each do |example, states|
  changed_owner = states[:both][:target] != states[:sibling][:target]
  raise unless changed_owner == (example != :alias_last)
  states.each do |state, row|
    fail_read = example == :changed && state == :sibling
    decisions = row.fetch(:decisions)
    raise unless decisions[:read][:included] == !fail_read && decisions[:wide][:included]
    raise unless decisions[:strict] == { included: false, counterexample: nil }
    raise unless !fail_read || decisions[:read][:counterexample].is_a?(String)
    replay(example, state, row)
  end
end
puts "Use clients: 18 decisions matched Steep and Scarp, 13 Ruby results. A changed owner broke only the narrow nullable client."
