import Rbs.Binding

open Rbs.Binding

private def str (v : String) : Rbs.Reader.Return := .scalar (.string v)
private def exampleSig : Signature :=
  ⟨⟨⟨false, .string⟩, some (str "jam")⟩, "name", ⟨⟨false, .string⟩, some (str "none")⟩⟩
private def kw : Call := ⟨none, some ("name", str "tea")⟩
private def pos : Call := ⟨some (str "tea"), none⟩

example : check exampleSig kw pos = .changed (.defaulted (str "jam"), .given (str "tea"))
    (.given (str "tea"), .defaulted (str "none")) := by decide
example : check exampleSig kw ⟨none, some ("other", str "tea")⟩ = .invalid := by decide
example : check exampleSig kw ⟨some .nilValue, none⟩ = .invalid := by decide
example : check exampleSig kw kw = .preserved (.defaulted (str "jam"), .given (str "tea")) := by decide
