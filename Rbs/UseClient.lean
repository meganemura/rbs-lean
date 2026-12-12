import Rbs.UseMap
import Rbs.Reader

/- A nullable reader and one call on a present value. The method result
table is supplied separately from import lookup. -/
namespace Rbs.UseClient
open SorterUses UseMap Reader

abbrev Lookup := Path → Option Domain

def includesNil (d : Domain) : Domain := { d with nullable := true }

def Supports (d c : Domain) : Prop :=
  Reader.Accepts c .nilValue ∧ (∀ v, Reader.Accepts d v → Reader.Accepts c v)

theorem result_iff (d c : Domain) :
    Rbs.checkSpec (includesNil d).field c.field = true ↔ Supports d c := by
  rw [Reader.inclusion_iff]
  constructor
  · intro h
    refine ⟨h .nilValue rfl, ?_⟩
    intro v hv
    cases v with
    | nilValue => exact h .nilValue rfl
    | scalar v => exact h (.scalar v) hv
  · rintro ⟨nilok, present⟩ v hv
    cases v with
    | nilValue => exact nilok
    | scalar v => exact present (.scalar v) hv

def check (s : Snapshot) (key : String) (lookup : Lookup) (consumer : Domain) : Bool :=
  match (target s key []).bind lookup with
  | none => false
  | some d => Rbs.checkSpec (includesNil d).field consumer.field

theorem check_iff (s : Snapshot) (key : String) (lookup : Lookup) (consumer : Domain) :
    check s key lookup consumer = true ↔ ∃ path d,
      target s key [] = some path ∧ lookup path = some d ∧ Supports d consumer := by
  unfold check
  cases target s key [] with
  | none => simp
  | some path =>
    cases h : lookup path <;> simp [h, result_iff]

/-- Once the two zero-argument method results have been looked up, the
original nullable return is the strongest previously accepted requirement.
The owners of the methods may be different. -/
theorem preserves_iff (before after : Domain) :
    Rbs.checkSpec (includesNil after).field (includesNil before).field = true ↔
      ∀ c, Supports before c → Supports after c := by
  rw [Reader.inclusion_iff]
  have equivalent (d c : Domain) :
      Supports d c ↔ ∀ v, Reader.Accepts (includesNil d) v → Reader.Accepts c v := by
    rw [← result_iff, Reader.inclusion_iff]
  constructor
  · intro h c old
    exact (equivalent after c).mpr fun v hv => (equivalent before c).mp old v (h v hv)
  · intro h
    exact (equivalent after (includesNil before)).mp
      (h _ ((equivalent before (includesNil before)).mpr (fun _ hv => hv)))

end Rbs.UseClient
