/-! The observed factory send may be under a block. A terminal assertion
on that block filters its end line and then recurses into the send. -/
namespace Rbs.TypeArgumentPrecedence

structure Form where
  openingApplication : Bool
  closingAssertion : Bool
  hasBlock : Bool

inductive Route where
  | terminalAssertion
  | explicitApplication
  | ordinaryFactory
  deriving DecidableEq

def sendRoute (openingApplication closingAssertion : Bool) : Route :=
  if closingAssertion then .terminalAssertion
  else if openingApplication then .explicitApplication
  else .ordinaryFactory

def argumentRoute (form : Form) : Route :=
  if form.hasBlock && form.closingAssertion then sendRoute form.openingApplication false
  else sendRoute form.openingApplication form.closingAssertion

def interiorVisible (form : Form) : Bool := argumentRoute form != .ordinaryFactory

def outerAttached (form : Form) : Bool := argumentRoute form == .explicitApplication

def bodyVisible (form : Form) : Bool := form.hasBlock

theorem interior_iff (form : Form) :
    interiorVisible form = (form.openingApplication || (form.closingAssertion && !form.hasBlock)) := by
  rcases form with ⟨openingApplication, closingAssertion, hasBlock⟩
  cases openingApplication <;> cases closingAssertion <;> cases hasBlock <;> rfl

theorem outer_attached_iff (form : Form) :
    outerAttached form = (form.openingApplication && (!form.closingAssertion || form.hasBlock)) := by
  rcases form with ⟨openingApplication, closingAssertion, hasBlock⟩
  cases openingApplication <;> cases closingAssertion <;> cases hasBlock <;> rfl

/-- A terminal assertion re-enters a block's child send during parsing.
The child's own application wrapper is not passed in as the enclosing
block's method application during checking in the observed forms. -/
def outerRead (form : Form) : Bool :=
  outerAttached form && !(form.hasBlock && form.closingAssertion)

theorem outer_read_iff (form : Form) :
    outerRead form = (form.openingApplication && !form.closingAssertion) := by
  rcases form with ⟨openingApplication, closingAssertion, hasBlock⟩
  cases openingApplication <;> cases closingAssertion <;> cases hasBlock <;> rfl

theorem attached_without_read_iff (form : Form) :
    (outerAttached form && !outerRead form) =
      (form.openingApplication && form.closingAssertion && form.hasBlock) := by
  rcases form with ⟨openingApplication, closingAssertion, hasBlock⟩
  cases openingApplication <;> cases closingAssertion <;> cases hasBlock <;> rfl

end Rbs.TypeArgumentPrecedence
