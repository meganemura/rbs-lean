# frozen_string_literal: true

require_relative "../../script/arithmetic_certificate"
require "language_server/protocol"
require "open3"
require "timeout"
require "tmpdir"
require "uri"

def observe_positions(dir, sources, encodings)
  transport = LanguageServer::Protocol::Transport::Io
  rows = {}
  Open3.popen3(Gem.ruby, Gem.bin_path("steep", "steep"), "langserver", "-j1",
               "--no-command-socket", chdir: dir) do |input, output, errors, process|
    log = Thread.new { errors.read }
    messages = transport::Reader.new(output).enum_for(:read)
    writer = transport::Writer.new(input)
    paths = sources.keys.to_h { |file| [URI::File.build(path: file).to_s, file] }

    begin
      Timeout.timeout(30) do
        writer.write(jsonrpc: "2.0", id: 1, method: "initialize", params: {
          rootUri: URI::File.build(path: dir).to_s,
          capabilities: { general: { positionEncodings: encodings } }
        })
        message = messages.find { |entry| entry[:id] == 1 }
        capabilities = message.fetch(:result).fetch(:capabilities)
        raise "changed negotiated encoding: #{capabilities.inspect}" if capabilities.key?(:positionEncoding)

        writer.write(jsonrpc: "2.0", method: "initialized", params: {})
        writer.write(jsonrpc: "2.0", id: "check", method: "$/steep/typecheck", params: {
          code_paths: [], signature_paths: sources.keys.map { ["app", _1] }, library_paths: [], inline_paths: []
        })
        messages.each do |entry|
          break if entry[:id] == "check"
          next unless entry[:method] == "textDocument/publishDiagnostics"
          path = paths.fetch(entry.fetch(:params).fetch(:uri))
          diagnostic = Reader.only(entry.fetch(:params).fetch(:diagnostics), "signature diagnostic")
          raise "unexpected diagnostic" unless diagnostic.fetch(:code) == "RBS::UnknownTypeName"
          rows[path] = diagnostic.fetch(:range).values_at(:start, :end).map do |position|
            raise "unexpected diagnostic line" unless position.fetch(:line).zero?
            position.fetch(:character)
          end
        end
        writer.write(jsonrpc: "2.0", id: 2, method: "shutdown")
        raise "shutdown failed" unless messages.any? { |entry| entry[:id] == 2 && !entry[:error] }
        writer.write(jsonrpc: "2.0", method: "exit")
        raise log.value unless process.value.success?
      end
    ensure
      Process.kill("TERM", process.pid) if process.alive?
    end
  end
  rows
end

lean = +"import Rbs.SourcePosition\nopen Rbs.SourcePosition\n"
Dir.mktmpdir do |dir|
  sources = {
    File.join(dir, "plain.rbs") => "%a{plain} type plain = Missing",
    File.join(dir, "emoji.rbs") => "%a{🍀} type emoji = Missing"
  }
  sources.each { |path, line| File.write(path, "#{line}\n") }
  File.write(File.join(dir, "Steepfile"), "target :app do\n  signature \"*.rbs\"\nend\n")
  [%w[utf-16], %w[utf-8 utf-16]].each do |encodings|
    rows = observe_positions(dir, sources, encodings)
    sources.each do |path, line|
      start = line.index("Missing")
      expected = [start, start + "Missing".length]
      actual = rows.fetch(path)
      raise "unexpected diagnostic columns #{actual.inspect}" unless actual == expected
      chars = line.codepoints.map { "Char.ofNat #{_1}" }.join(", ")
      actual.zip(expected).each do |col, index|
        utf16 = line[0, index].encode("UTF-16LE").bytesize / 2
        aligned = utf16 == col ? index : index - 1
        lean << "example : decode .scalar [#{chars}] #{col} = some #{index} := rfl\n"
        lean << "example : decode .utf16 [#{chars}] #{col} = some #{aligned} := rfl\n"
        lean << "example : decode .utf16 [#{chars}] #{utf16} = some #{index} := rfl\n"
      end
    end
  end
end

ArithmeticCertificate.replay(lean)
puts "Steep LSP: checked both encoding offers and eight diagnostic endpoints, including the shift after an emoji."
