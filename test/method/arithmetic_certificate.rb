# frozen_string_literal: true

require_relative "../../script/arithmetic_certificate"

def invoke(args, expected, kind = nil)
  out, err, status = Open3.capture3(RbConfig.ruby, File.expand_path("../../script/arithmetic_certificate.rb", __dir__), *args)
  abort [args.first, out, err].inspect unless status.exitstatus == expected
  if expected.zero?
    abort err unless err.empty?
  else
    abort out unless out.empty?
    report = JSON.parse(err)
    abort report.inspect unless report.fetch("status") == kind
  end
  out
end

Dir.mktmpdir("price-replay") do |dir|
  before = "class Price\n  def total(amount, tax: -3)\n    amount + (tax || -1)\n  end\nend\n"
  after = before.sub("amount + (tax || -1)", "(tax || -1) + amount")
  signature = "class Price\n  def total: (Integer, ?tax: Integer?) -> Integer\nend\n"
  paths = %w[old.rb old.rbs new.rb new.rbs].map { |name| File.join(dir, name) }
  inputs = [before, signature, after, signature]
  paths.zip(inputs).each { |file, text| File.binwrite(file, text) }
  file = File.join(dir, "price.lean")
  selector = "Price#total"
  issue = ["issue", selector, *paths]
  verify = ["verify", selector, *paths, file]
  proof = invoke(issue, 0)
  File.binwrite(file, proof)
  answer = JSON.parse(invoke(verify, 0))
  abort answer.inspect unless answer.fetch("sha256") == Digest::SHA256.hexdigest(proof) &&
                              answer.fetch("status") == "verified"
  # Even inconsequential whitespace changes invalidate the old certificate.
  paths.zip(inputs).each do |path, text|
    File.binwrite(path, text + "\n")
    invoke(verify, 1, "mismatch")
    File.binwrite(path, text)
  end
  [proof + "\n#check Nat\n", proof.sub("by decide +kernel", "by trivial"), ""].each do |changed|
    File.binwrite(file, changed)
    invoke(verify, 1, "mismatch")
  end

  # Forging the right hashes and the canonical theorem statement is
  # insufficient. The Lean kernel must still check the new computation.
  different = after.sub("tax || -1", "tax || -2")
  File.binwrite(paths[2], different)
  invoke(issue, 1, "different")
  forged = ArithmeticCertificate.render(selector, *[before, different].map { Arithmetic.parse(selector, _1, signature) })
  File.binwrite(file, forged)
  invoke(verify, 2, "unsupported")
  File.binwrite(paths[2], after.sub("+ amount", "* amount"))
  invoke(issue, 2, "unsupported")
end
puts "Replayed an arithmetic certificate and rejected four changed files, three modified proofs, a false claim and an unsupported expression."
