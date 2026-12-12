import Std

/-!
A local holds a value. Copying a reference saves the value at that point,
even if the source variable is subsequently assigned a different value.
There is no operation on the referenced object in this language.
-/

namespace Rbs.Origins

abbrev Copy := String × String -- destination, source
abbrev Env (α : Type) := String → Option α

def initial (params : List String) (args : Fin params.length → α) : Env α :=
  fun name =>
    if h : params.idxOf name < params.length then some (args ⟨_, h⟩)
    else none

private theorem index_eq (ps : List String) (distinct : ps.Nodup) (i : Fin ps.length) :
    ps.idxOf (ps.get i) = i.val := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    obtain ⟨notIn, nodup⟩ := List.nodup_cons.mp distinct
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have ne : p ≠ ps.get i := fun e => notIn (e ▸ List.get_mem ps i)
      change (p :: ps).idxOf (ps.get i) = i.val + 1
      rw [List.idxOf_cons, beq_eq_false_iff_ne.mpr ne, ih nodup i]
      rfl

theorem initial_at (ps : List String) (distinct : ps.Nodup) (args : Fin ps.length → α)
    (i : Fin ps.length) : initial ps args (ps.get i) = some (args i) := by
  unfold initial
  split
  · exact congrArg (fun j => some (args j)) (Fin.ext (index_eq ps distinct i))
  · rename_i h
    exact False.elim (h (List.idxOf_lt_length_iff.mpr (List.get_mem ps i)))

private def collect (env : Env α) : List String → Option (List α)
  | [] => some []
  | x :: xs => do
      let v ← env x
      return v :: (← collect env xs)

def run (env : Env α) (copies : List Copy) (reads : List String) : Option (List α) :=
  match copies with
  | [] => collect env reads
  | (dst, src) :: rest => do
      let v ← env src
      run (fun x => if x == dst then some v else env x) rest reads

def execute (ps : List String) (copies : List Copy) (reads : List String)
    (args : Fin ps.length → α) : Option (List α) :=
  run (initial ps args) copies reads

def positions (ps : List String) (copies : List Copy) (reads : List String) :
    Option (List (Fin ps.length)) :=
  execute ps copies reads id

private theorem collect_map (f : α → β) (env : Env α) (reads : List String) :
    collect (fun x => (env x).map f) reads = (collect env reads).map (List.map f) := by
  induction reads with
  | nil => rfl
  | cons x xs ih =>
    simp only [collect, ih]
    cases env x <;> cases collect env xs <;> rfl

theorem run_map (f : α → β) (env : Env α) (copies : List Copy) (reads : List String) :
    run (fun x => (env x).map f) copies reads = (run env copies reads).map (List.map f) := by
  induction copies generalizing env with
  | nil => exact collect_map f env reads
  | cons pair rest ih =>
    obtain ⟨dst, src⟩ := pair
    cases h : env src with
    | none => simp [run, h]
    | some v =>
      have update : (fun x => if x == dst then some (f v) else (env x).map f) =
          fun x => (if x == dst then some v else env x).map f := by
        funext x
        split <;> rfl
      simp only [run, h, Option.map_some, Option.bind_eq_bind, Option.bind_some, update, ih]

/-- Specializing to position numbers suffices for arbitrary parameter values,
including initial arguments that are equal or share an object. -/
theorem execute_map (ps : List String) (copies : List Copy) (reads : List String)
    (args : Fin ps.length → α) :
    execute ps copies reads args = (positions ps copies reads).map (List.map args) := by
  have h : initial ps args = fun x => (initial ps id x).map args := by
    funext x
    unfold initial
    split <;> rfl
  unfold positions execute
  rw [h, run_map]

theorem positions_iff (ps : List String) (copies : List Copy) (reads : List String)
    (is : List (Fin ps.length)) :
    positions ps copies reads = some is ↔
      ∀ (α : Type) (args : Fin ps.length → α), execute ps copies reads args = some (is.map args) := by
  constructor
  · intro h α args
    rw [execute_map, h]
    rfl
  · intro h
    simpa [positions] using h (Fin ps.length) id

theorem unbound_iff (ps : List String) (copies : List Copy) (reads : List String)
    (args : Fin ps.length → α) :
    positions ps copies reads = none ↔ execute ps copies reads args = none := by
  rw [execute_map]
  simp

/-- Pass two arguments to a writer. Even if both methods rebind their
    formals, the final store must use the caller's selected arguments.
    The order of the writer's parameters is fixed by its contract. -/
def relay (ps : List String) (before : List Copy) (passed : List String)
    (array value : String) (inside : List Copy) (stored : List String)
    (args : Fin ps.length → α) : Option (List α) :=
  match execute ps before passed args with
  | some [x, y] => execute [array, value] inside stored (fun i => if i.val = 0 then x else y)
  | _ => none

theorem relay_iff (ps : List String) (before : List Copy) (passed : List String)
    (array value : String) (inside : List Copy) (stored : List String)
    (i j : Fin ps.length)
    (writer : positions [array, value] inside stored = some [⟨0, by simp⟩, ⟨1, by simp⟩]) :
    positions ps before passed = some [i, j] ↔
      ∀ (α : Type) (args : Fin ps.length → α),
        relay ps before passed array value inside stored args = some [args i, args j] := by
  constructor
  · intro h α args
    unfold relay
    rw [execute_map, h]
    simp [execute_map, writer]
  · intro h
    specialize h (Fin ps.length) id
    unfold relay at h
    rw [execute_map] at h
    cases hp : positions ps before passed with
    | none => simp [hp] at h
    | some xs =>
      match xs with
      | [x, y] => simpa [hp, execute_map, writer] using h
      | [] | [_] | _ :: _ :: _ :: _ => simp [hp] at h

end Rbs.Origins
