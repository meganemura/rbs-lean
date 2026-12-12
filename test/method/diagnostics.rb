# frozen_string_literal: true

require "scarp"

def typecheck(name, dir, *args)
  path = "#{dir}/#{name}.yml"
  output, status = Open3.capture2e(*args, "--save-expectations=#{path}", chdir: dir)
  abort output unless status.success?
  YAML.safe_load_file(path).flat_map do |file|
    file.fetch("diagnostics").map do |diagnostic|
      [file.fetch("file"), diagnostic.dig("range", "start", "line"), diagnostic.fetch("code")]
    end
  end
end
