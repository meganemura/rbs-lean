import Rbs.MixinSuper

open Rbs.MixinSuper

example : ancestors [] "Item" ["Extra", "Discount"] ["Base"] =
    ["Item", "Extra", "Discount", "Base"] :=
  later_include_precedes "Item" "Extra" "Discount" "Base"

example : ancestors ["Shell", "Wrapper"] "Item" [] ["Base"] =
    ["Shell", "Wrapper", "Item", "Base"] :=
  later_prepend_precedes "Shell" "Wrapper" "Item" "Base"

example : evalChain ["Item", "Extra", "Discount", "Base"] "total"
    [⟨"Item", "total", .superAdd 10⟩, ⟨"Extra", "total", .superAdd 1⟩,
     ⟨"Discount", "total", .superAdd (-5)⟩, ⟨"Base", "total", .const 5⟩] =
    .ok 11 ["Item", "Extra", "Discount", "Base"] :=
  two_include_value

example : evalChain ["Shell", "Wrapper", "Item", "Base"] "total"
    [⟨"Shell", "total", .superAdd 2⟩, ⟨"Wrapper", "total", .superAdd 1⟩,
     ⟨"Item", "total", .superAdd 10⟩, ⟨"Base", "total", .const 100⟩] =
    .ok 113 ["Shell", "Wrapper", "Item", "Base"] :=
  two_prepend_value

example : evalChain ["Item", "Base"] "total" [⟨"Item", "total", .superAdd 1⟩] =
    .noMethod ["Item"] :=
  no_superclass_method "Item" "Base" "total" 1 (by decide)
