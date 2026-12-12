import Rbs.Tuple

namespace TupleExample
open Rbs

def integer : Reader.Domain := ⟨false, .integer⟩
def text : Reader.Domain := ⟨false, .string⟩
def wider : Reader.Domain := ⟨false, .union .integer .string⟩

example : Tuple.check .read [integer] [wider] = .ok := rfl

example : Tuple.check .shared [integer] [wider] =
    .writeFailure [.scalar (.integer 0)] 0 (.scalar (.string "")) := rfl

example : Tuple.check .shared [integer, text] [integer, {text with nullable := true}] =
    .writeFailure [.scalar (.integer 0), .scalar (.string "s")] 1 .nilValue := rfl

example : Tuple.check .read [] [{text with nullable := true}] = .readFailure [] := rfl

example : Tuple.check .shared [integer, text] [integer, text] = .ok := rfl

end TupleExample
