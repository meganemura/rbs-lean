import Rbs.TypeArgumentSpelling

open Rbs.TypeArgumentSpelling

example : judge (spelling "pick") (spelling "saved") (some ["String"]) (some ["String"]) = .spelling :=
  pick_to_saved

example : judge (spelling "pick") (spelling "pick") (some ["String"]) (some ["String"]) = .preserved :=
  pick_kept
