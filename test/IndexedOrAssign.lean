import Rbs.IndexedOrAssign

open Rbs.IndexedOrAssign

namespace IndexedExample

inductive Step | receiver | index | read | rhs | write
  deriving DecidableEq

abbrev State := List Step

def emit (step : Step) (fail : Option Step) (value : α) : Run State Step α := fun log =>
  (if fail = some step then .error step else .ok value, log ++ [step])

def exampleOps (initial : Option Int) (fail : Option Step) :
    Operations State Step Unit (Option Int) where
  receiver := emit .receiver fail ()
  index := emit .index fail 0
  read := fun _ _ => emit .read fail initial
  truthy := Option.isSome
  rhs := emit .rhs fail (some 7)
  write := fun _ _ _ => emit .write fail ()

example : original (exampleOps none none) [] =
    (.ok (some 7), [.receiver, .index, .read, .rhs, .write]) := rfl

example : repeated (exampleOps none none) [] =
    (.ok (some 7), [.receiver, .index, .read, .receiver, .index, .rhs, .write]) := rfl

example : original (exampleOps (some 0) (some .rhs)) [] =
    (.ok (some 0), [.receiver, .index, .read]) := rfl

example : original (exampleOps none (some .write)) [] =
    (.error .write, [.receiver, .index, .read, .rhs, .write]) := rfl

example (old : Option Int) (fail : Option Step) (state : State) :
    cached (exampleOps old fail) state = original (exampleOps old fail) state :=
  cached_preserves _ _

end IndexedExample
