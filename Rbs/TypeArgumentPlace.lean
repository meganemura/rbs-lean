import Rbs.TypeArgumentInventory

/-! Two selectors that spell the same call are different sites when
their places in the file differ. One site does not cover both.
Exchanging their type arguments is not the same inventory. -/

namespace Rbs.TypeArgumentPlace

open Rbs.TypeArgumentInventory

theorem duplicate_place (place : String) : ¬ ([place, place]).Nodup := by
  simp [List.nodup_cons]

/-- A pairing that names only one selector drops the other. -/
theorem one_site_drops (first second : String) (before after : List Row)
    (distinct : first ≠ second) :
    judge [first, second] [first, second] [(first, first)] before after = .coverage := by
  refine dropped_call [first, second] [first, second] [(first, first)] before after second ?_ ?_
  · simp
  · intro named
    simp [rights] at named
    exact distinct named.symm

def movedBefore : String := "229"

def retainedBefore : String := "262"

def movedAfter : String := "226"

def retainedAfter : String := "280"

def placeCallsBefore : List String := [movedBefore, retainedBefore]

def placeCallsAfter : List String := [movedAfter, retainedAfter]

def placeLinks : List Link := [(movedBefore, movedAfter), (retainedBefore, retainedAfter)]

def placeRowsBefore : List Row :=
  [(movedBefore, some ["String"]), (retainedBefore, some ["Symbol"])]

def placeRowsAfter : List Row :=
  [(movedAfter, some ["String"]), (retainedAfter, some ["Symbol"])]

def exchangedAfter : List Row :=
  [(movedAfter, some ["Symbol"]), (retainedAfter, some ["String"])]

theorem places_preserved :
    judge placeCallsBefore placeCallsAfter placeLinks placeRowsBefore placeRowsAfter = .preserved := by
  decide

theorem one_selector :
    judge placeCallsBefore placeCallsAfter [(movedBefore, movedAfter)] placeRowsBefore placeRowsAfter =
      .coverage := by
  decide

theorem exchanged_arguments :
    judge placeCallsBefore placeCallsAfter placeLinks placeRowsBefore exchangedAfter =
      .different movedBefore movedAfter (some ["String"]) (some ["Symbol"]) := by
  decide

end Rbs.TypeArgumentPlace
