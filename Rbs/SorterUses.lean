import Std

/-!
Model explicit use bindings with distinct local names. An import
supplies the head of an unqualified path. Name resolution otherwise
uses a fixed partial lookup, shared across the two programs.
-/
namespace Rbs.SorterUses

abbrev Path := List String
abbrev Binding := String × Path
abbrev Fallback := String → Option Path

inductive Item (α : Type) where
  | useName (entry : Binding)
  | decl (value : α)

def contents (keep : Bool) (imports : List Binding) (sorted : List α) : List (Item α) :=
  (if keep then imports.map Item.useName else []) ++ sorted.map Item.decl

def collect (items : List (Item α)) : List Binding :=
  items.filterMap fun
    | .useName entry => some entry
    | .decl _ => none

theorem forwarded (keep : Bool) (imports : List Binding) (sorted : List α) :
    collect (contents keep imports sorted) = if keep then imports else [] := by
  cases keep <;> simp [contents, collect, List.filterMap_map, Function.comp_def]

def resolve (imports : List Binding) (fallback : Fallback) (name : String) (suffix : Path) :=
  ((imports.lookup name).or (fallback name)).map (· ++ suffix)

private theorem append_iff (x y : Option Path) (suffix : Path) :
    x.map (· ++ suffix) = y.map (· ++ suffix) ↔ x = y := by
  cases x <;> cases y <;> simp

/-- Discarding imports is harmless at a given reference precisely when
the head is unbound by use or the fallback selects that same path. -/
theorem reference_iff (keep : Bool) (imports : List Binding) (sorted : List α)
    (fallback : Fallback) (name : String) (suffix : Path) :
    resolve (collect (contents keep imports sorted)) fallback name suffix =
      resolve imports fallback name suffix ↔
      keep = true ∨ imports.lookup name = none ∨ imports.lookup name = fallback name := by
  rw [forwarded]
  cases keep
  · simp only [resolve, append_iff]
    cases h : imports.lookup name <;> simp [Option.or, eq_comm]
  · simp

/-- When an explicit binding is dropped and there is no fallback,
the unqualified name loses its resolution. -/
theorem missing (imports : List Binding) (sorted : List α)
    (fallback : Fallback) (name : String) (suffix path : Path)
    (bound : imports.lookup name = some path) (absent : fallback name = none) :
    resolve imports fallback name suffix = some (path ++ suffix) ∧
    resolve (collect (contents false imports sorted)) fallback name suffix = none := by
  simp [resolve, bound, absent, forwarded, Option.or]

/-- A competing fallback can hide the loss while changing the owner. -/
theorem rebound (imports : List Binding) (sorted : List α)
    (fallback : Fallback) (name : String) (suffix path other : Path)
    (bound : imports.lookup name = some path) (present : fallback name = some other)
    (different : path ≠ other) :
    resolve (collect (contents false imports sorted)) fallback name suffix = some (other ++ suffix) ∧
    resolve (collect (contents false imports sorted)) fallback name suffix ≠
      resolve imports fallback name suffix := by
  simp [resolve, bound, present, forwarded, Option.or, Ne.symm different]

end Rbs.SorterUses
