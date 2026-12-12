# frozen_string_literal: true

require_relative "../../script/type_argument_span"

data = TypeArgumentSpan.report
rows = data[:rows]
raise unless rows.size == 14 && data[:runtime] == [["bit_length", "s"]] * 14
integer = "::Integer"
array = "::Array[::Integer]"
hash = "::Hash[::Integer, ::String]"
emoji = '"🍀,"'
keys = [integer, integer, integer, integer, integer, "(::Integer | nil)", array, array,
        hash, hash, emoji, emoji, "(::Integer | ::String)", hash]
lost = [5, 7, 15, 19, 21, 25]
data[:workers].each do |mode, worker|
  %w[wrong right].each do |kind|
    report = worker.fetch(kind)
    raise unless report["types"].size == 14 && report["parsed"].size == 13 && report["trace"].size == 13
    errors = []
    rows.zip(keys, report["types"]).each do |row, key, call|
      line = row[:line]
      short = mode == :installed && lost.include?(line)
      if short
        errors << [line, "Ruby::InsufficientTypeArgument"]
      elsif kind == "wrong"
        errors << [line + 1, "Ruby::NoMethod"]
      end
      pair = short ? "untyped, untyped" : "#{key}, ::String"
      result = "::Hash[#{pair}]"
      raise call.inspect unless call["declaration"] == "[K, V] (::hash[K, V] hash) -> ::Hash[K, V]" &&
        call["selected"] == "(::hash[#{pair}]) -> #{result}" && call["result"] == result &&
        call["fetched"] == (short ? "untyped" : "::String")
      next unless row[:text]
      parsed = report["parsed"].fetch(line.to_s)
      entries = parsed.fetch("items")
      expected = short ? [key] : [key, "::String"]
      raise entries.inspect unless entries.map { _1.fetch("type") } == expected &&
        report["trace"].fetch(line.to_s).fetch("arguments") == expected
      entries.each_with_index do |item, i|
        slot = row[:slots].fetch(i)
        raise item.inspect unless item["span"] == slot[:span] && item["source"] == slot[:source]
      end
    end
    raise report["errors"].inspect unless report["errors"] == errors
  end
end

# A comment consumes a same-line closing bracket. A newline leaves
# the bracket visible without splitting a string literal containing #.
stock = data[:workers][:installed]["grammar"]
grouped = data[:workers][:grouped]["grammar"]
pair = ["::Integer", "::String"]
raw = ["Integer", "String"]
literal = '"#,"'
raise unless grouped.map { _1["arguments"] } ==
  [pair, pair, [integer], nil, nil, pair, pair, [literal, "::String"], ["::String"]]
raise unless grouped.map { _1["tuple"] } ==
  [raw, raw, nil, nil, nil, raw, raw, [literal, "String"], ["String"]]
raise unless grouped.map { _1["same_line"] } == [nil, raw, nil, nil, nil, raw, nil, nil, nil]
raise unless stock.map { _1["arguments"] } ==
  [[integer], [integer], [integer], nil, nil, pair, pair, [literal], ["::String"]]

Dir.mktmpdir do |dir|
  path = File.join(dir, "TypeArgumentSpanProbe.lean")
  File.write(path, TypeArgumentSpan.lean(data))
  out, err, status = Open3.capture3("lake", "env", "lean", "-DwarningAsError=true", path)
  abort out + err unless status.success?
end

# Reject using a UTF-8 byte offset for the second type after an emoji.
entry = data[:workers][:grouped]["wrong"]["parsed"].fetch("21")
second = entry["items"].last
raise unless second["span"] == [8, 14]
second["span"][0] = entry["text"][0...8].bytesize
begin
  TypeArgumentSpan.lean(data)
  raise "accepted a byte offset"
rescue RuntimeError => e
  raise unless e.message == "wrong source"
end
puts "Type argument spans: replayed 52 ranges and rejected byte drift. Steep reported 8 of 14 errors, the worker all 14."
puts "The worker accepted 14 upcase controls. Nine syntax probes included trailing comments and invalid syntax."
