import Rbs.ConstructedReader

open Rbs.ConstructedReader

private def entry : Rbs.KeywordReaders.Constructor :=
  ⟨["name", "decl", "context"], [("@name", "name"), ("@decl", "decl"), ("@context", "context")],
    ["name", "context", "decl"]⟩

private def slot (v : String) : Rbs.GenericReader.Reader := ⟨"SingleEntry", ["N", "D"], v⟩

example : Transfers entry 0 "name" (slot "N") (slot "N") "SingleEntry" ["Symbol", "Global"] :=
  (transfer_iff (j := 0) (k := 0) (a := "Symbol") (b := "Symbol")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).mpr rfl

example : ¬Transfers entry 0 "name" (slot "N") (slot "D") "SingleEntry" ["Symbol", "Global"] := by
  rw [transfer_iff (j := 0) (k := 1) (a := "Symbol") (b := "Global")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

example : Transfers entry 0 "name" (slot "N") (slot "D") "SingleEntry" ["Symbol", "Symbol"] :=
  (transfer_iff (j := 0) (k := 1) (a := "Symbol") (b := "Symbol")
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).mpr rfl
