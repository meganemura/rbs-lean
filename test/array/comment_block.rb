# frozen_string_literal: true

# Follow the tuple in the installed RBS CommentBlock, without reducing
# its Prism::Comment element to an integer or string in the model.
module CommentBlockStore
  module_function

  def read(source)
    parsed = Prism.parse(source)
    raise ArgumentError, "invalid Ruby" unless parsed.success?
    root = parsed.value
    init = root.breadth_first_search { _1.is_a?(Prism::DefNode) && _1.name == :initialize }
    each = init&.body&.body&.find do |node|
      node.is_a?(Prism::CallNode) && node.name == :each &&
        GuardedArray.local(node.receiver) == :comments && !node.arguments && node.block.is_a?(Prism::BlockNode)
    end
    body = each&.block&.body
    raise ArgumentError, "expected the comments loop" unless body.is_a?(Prism::StatementsNode)
    initial, branch = body.body
    unless initial.is_a?(Prism::LocalVariableWriteNode) && initial.depth.zero? &&
           initial.value.is_a?(Prism::ArrayNode) && initial.value.elements.none? { _1.is_a?(Prism::SplatNode) } &&
           branch.is_a?(Prism::UnlessNode) && !branch.else_clause &&
           branch.predicate.slice == "comment.location.slice.start_with?(prefix_str)" &&
           branch.statements.is_a?(Prism::StatementsNode)
      raise ArgumentError, "expected a fresh tuple followed by the prefix check"
    end
    store = Reader.only(branch.statements.body, "tuple store")
    unless GuardedArray.call?(store, :[]=, [initial.name], 2) && store.attribute_write?
      raise ArgumentError, "expected an indexed write to the fresh tuple"
    end
    { length: initial.value.elements.length,
      index: GuardedArray.natural(store.arguments.arguments.first) }
  end

  def check(source)
    req = read(source).merge(id: "comment_block", access: "overwrite")
    oracle([req], "--array").first
  end
end

impl = RBS::AST::Ruby::CommentBlock.instance_method(:initialize)
source = File.read(impl.source_location.first)
abort unless CommentBlockStore.read(source) == { length: 2, index: 1 }
abort unless CommentBlockStore.check(source).fetch("ok")
[2, 3].each do |index|
  mutated = source.sub("tuple[1] = 1", "tuple[#{index}] = 1")
  abort unless CommentBlockStore.check(mutated).fetch("failed") == ["extends"]
end

sample = "# one\n#two\n"
buffer = RBS::Buffer.new(name: "sample.rb", content: sample)
block = RBS::AST::Ruby::CommentBlock.new(buffer, Prism.parse(sample).comments)
abort unless block.offsets.map(&:length) == [2, 2] && block.offsets.map(&:last) == [2, 1]
puts "RBS CommentBlock kept both tuple slots under both prefix cases. Two extended indices were rejected."
