import Rbs.SwapSites

open Rbs.SwapSites

private def sites : List Site :=
  [⟨"Base[".toList, "X".toList, ", ".toList, "YY".toList, [true]⟩,
   ⟨"] Child[".toList, "語".toList, ", ".toList, "語".toList, [false, true]⟩]

private def before := "Base[X, YY] Child[語, 語]".toList
private def after := "Base[YY, X] Child[語, 語]".toList

example : check sites [']'] before after = some [[true], [false, true]] := by decide +kernel
example : check sites [']'] before before = none := by decide +kernel
example : check sites [']'] before (after ++ [' ']) = none := by decide +kernel
example : check sites [']'] (before ++ [' ']) after = none := by decide +kernel
example : ([true, false], after) ∈ enumerate [']'] sites :=
  (choices_iff (sites := sites) (tail := [']']) (before := before) (after := after)
    (plans := [[true], [false, true]]) (by decide +kernel) _).mp (by decide +kernel)

private def mixedWidths : Site :=
  ⟨"🍀[".toList, "X".toList, ", ".toList, "茶".toList, [true]⟩

example : (utf8 (emit mixedWidths true)).length = 11 := by decide +kernel

example :
    (utf8 (emit mixedWidths true ++ [']'])).drop (utf8 (emit mixedWidths false)).length =
      utf8 [']'] :=
  (byte_split mixedWidths true [']']).2
