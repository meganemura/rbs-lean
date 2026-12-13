/-! Method rename dispatch preservation under `include`, `prepend`, and `super`.

Ruby linearizes a class's ancestor chain as:
  `prepended ++ [self] ++ included ++ superclass_ancestors`
A `super` call inside a method owned by `owner` resumes lookup strictly after
`owner` in the receiver's linearized chain.

When `newName` is fresh across every owner in the receiver's ancestor chain,
renaming `oldName` to `newName` across the method table preserves both the
return value and the exact sequence of owners entered along the `super` chain
(including `NoMethodError` traces). -/
namespace Rbs.MixinSuper

inductive BodyOp where
  | const (n : Int)
  | superAdd (k : Int)
  | superMul (k : Int)
deriving DecidableEq, Repr

structure MethodEntry where
  owner : String
  name : String
  op : BodyOp
deriving DecidableEq, Repr

inductive LookupOutcome where
  | ok (value : Int) (trace : List String)
  | noMethod (trace : List String)
deriving DecidableEq, Repr

/-- Ruby's single-class ancestor linearization: prepended modules precede the
    class itself, included modules follow it, and superclass ancestors come last. -/
def ancestors (prepended : List String) (selfName : String)
    (included : List String) (parent : List String) : List String :=
  prepended ++ [selfName] ++ included ++ parent

def findMethod (table : List MethodEntry) (owner name : String) : Option BodyOp :=
  (table.find? fun m => m.owner == owner && m.name == name).map MethodEntry.op

/-- Evaluate a call to `name` along `chain`, recording every owner entered
    through `super`. -/
def evalChain (chain : List String) (name : String) (table : List MethodEntry) : LookupOutcome :=
  match chain with
  | [] => .noMethod []
  | owner :: rest =>
    match findMethod table owner name with
    | none => evalChain rest name table
    | some (.const n) => .ok n [owner]
    | some (.superAdd k) =>
      match evalChain rest name table with
      | .ok v tr => .ok (v + k) (owner :: tr)
      | .noMethod tr => .noMethod (owner :: tr)
    | some (.superMul k) =>
      match evalChain rest name table with
      | .ok v tr => .ok (v * k) (owner :: tr)
      | .noMethod tr => .noMethod (owner :: tr)

def renameEntry (oldName newName : String) (m : MethodEntry) : MethodEntry :=
  if m.name == oldName then { m with name := newName } else m

def renameTable (oldName newName : String) (table : List MethodEntry) : List MethodEntry :=
  table.map (renameEntry oldName newName)

def fresh (newName : String) (chain : List String) (table : List MethodEntry) : Bool :=
  chain.all fun owner => (findMethod table owner newName).isNone

private theorem findMethod_rename (oldName newName owner : String) (table : List MethodEntry)
    (hfresh : (findMethod table owner newName).isNone = true) :
    findMethod (renameTable oldName newName table) owner newName =
      findMethod table owner oldName := by
  induction table with
  | nil => rfl
  | cons m rest ih =>
    unfold findMethod renameTable at *
    by_cases hown : m.owner = owner
    · by_cases hold : m.name = oldName
      · simp [renameEntry, hown, hold]
      · by_cases hnew : m.name = newName
        · simp [hown, hnew] at hfresh
        · have hrest : ((List.find? (fun m => m.owner == owner && m.name == newName) rest).map
              MethodEntry.op).isNone = true := by
            simpa [hown, hnew] using hfresh
          simpa [renameEntry, hown, hold, hnew] using ih hrest
    · have hrest : ((List.find? (fun m => m.owner == owner && m.name == newName) rest).map
          MethodEntry.op).isNone = true := by
        simpa [hown] using hfresh
      by_cases hold : m.name = oldName <;> simpa [renameEntry, hown, hold] using ih hrest

/-- Renaming `oldName` to a fresh `newName` across any `prepend` / `include` /
    `superclass` ancestor chain preserves the return value and exact `super`
    dispatch trace. -/
theorem rename_preserves_chain (oldName newName : String) (chain : List String)
    (table : List MethodEntry) (hfresh : fresh newName chain table = true) :
    evalChain chain newName (renameTable oldName newName table) =
      evalChain chain oldName table := by
  induction chain with
  | nil => rfl
  | cons owner rest ih =>
    simp only [fresh, List.all_cons, Bool.and_eq_true] at hfresh
    obtain ⟨hhead, htail⟩ := hfresh
    have hfind := findMethod_rename oldName newName owner table hhead
    have hrest := ih htail
    simp only [evalChain, hfind, hrest]

/-- A later `include` is inserted before an earlier one. -/
theorem later_include_precedes (selfName later earlier parent : String) :
    ancestors [] selfName [later, earlier] [parent] = [selfName, later, earlier, parent] := by
  simp [ancestors]

/-- A later `prepend` is inserted before an earlier one. -/
theorem later_prepend_precedes (later earlier selfName parent : String) :
    ancestors [later, earlier] selfName [] [parent] = [later, earlier, selfName, parent] := by
  simp [ancestors]

/-- `super` with no definition after the caller is `NoMethodError` at that caller. -/
theorem no_superclass_method (owner parent name : String) (k : Int) (distinct : owner ≠ parent) :
    evalChain [owner, parent] name [⟨owner, name, .superAdd k⟩] = .noMethod [owner] := by
  simp [evalChain, findMethod, distinct]

/-- Omitting an included module from the rename causes `selfName`'s `super`
    to skip the module and jump directly to `base`. -/
theorem omitted_mixin_breaks_super (selfName disc base oldName newName : String)
    (discDelta selfDelta baseVal : Int)
    (hne : oldName ≠ newName) (hsd : selfName ≠ disc) (hsb : selfName ≠ base) (hdb : disc ≠ base) :
    evalChain (ancestors [] selfName [disc] [base]) newName
      [⟨disc, oldName, .superAdd discDelta⟩,
       ⟨selfName, newName, .superAdd selfDelta⟩,
       ⟨base, newName, .const baseVal⟩] ≠
    evalChain (ancestors [] selfName [disc] [base]) oldName
      [⟨disc, oldName, .superAdd discDelta⟩,
       ⟨selfName, oldName, .superAdd selfDelta⟩,
       ⟨base, oldName, .const baseVal⟩] := by
  simp [ancestors, evalChain, findMethod, hne, hsd, hsb, hdb, Ne.symm hsd, Ne.symm hdb]

theorem two_include_value :
    evalChain ["Item", "Extra", "Discount", "Base"] "total"
      [⟨"Item", "total", .superAdd 10⟩, ⟨"Extra", "total", .superAdd 1⟩,
       ⟨"Discount", "total", .superAdd (-5)⟩, ⟨"Base", "total", .const 5⟩] =
      .ok 11 ["Item", "Extra", "Discount", "Base"] := by decide

theorem two_prepend_value :
    evalChain ["Shell", "Wrapper", "Item", "Base"] "total"
      [⟨"Shell", "total", .superAdd 2⟩, ⟨"Wrapper", "total", .superAdd 1⟩,
       ⟨"Item", "total", .superAdd 10⟩, ⟨"Base", "total", .const 100⟩] =
      .ok 113 ["Shell", "Wrapper", "Item", "Base"] := by decide

end Rbs.MixinSuper
