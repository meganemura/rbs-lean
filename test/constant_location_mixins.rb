# frozen_string_literal: true

# CRuby replay for `Rbs.ConstantLocation` mixin lookup rules:
# - Prepending a module to an ancestor splits `const_get` (selects Mixin)
#   from `const_source_location` (selects Parent).
# - Including a module on the receiver agrees on Mixin for both lookups.

module Mixin
  MARKER_LINE = __LINE__ + 1
  MARKER = :mixin
end

class ParentWithPrepend
  prepend Mixin
  MARKER_LINE = __LINE__ + 1
  MARKER = :parent
end

class ChildOfPrependedParent < ParentWithPrepend
end

class BaseWithMarker
  MARKER_LINE = __LINE__ + 1
  MARKER = :base
end

class IncludeSelfOverBase < BaseWithMarker
  include Mixin
end

def assert_eq(label, actual, expected)
  return if actual == expected

  abort "#{label}: expected #{expected.inspect}, got #{actual.inspect}"
end

# 1. Prepend on ancestor: const_get and const_source_location diverge.
assert_eq("prepend-ancestor const_get", ChildOfPrependedParent.const_get(:MARKER), :mixin)
assert_eq(
  "prepend-ancestor const_source_location",
  ChildOfPrependedParent.const_source_location(:MARKER),
  [__FILE__, ParentWithPrepend::MARKER_LINE]
)

# 2. Include on receiver: const_get and const_source_location agree on Mixin.
assert_eq("include-receiver const_get", IncludeSelfOverBase.const_get(:MARKER), :mixin)
assert_eq(
  "include-receiver const_source_location",
  IncludeSelfOverBase.const_source_location(:MARKER),
  [__FILE__, Mixin::MARKER_LINE]
)

puts "Verified CRuby const_get vs const_source_location under ancestor prepend and receiver include."
