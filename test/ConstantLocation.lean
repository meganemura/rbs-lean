import Rbs.ConstantLocation

open Rbs.ConstantLocation Rbs.EditTransport

private def changed : Replacement := ⟨[65, 10, 80], [], [10], [10, 84]⟩
private def parentKey : Query := ⟨"Parent", "MARKER"⟩
private def trayKey : Query := ⟨"Tray", "MARKER"⟩
private def parentSite : Declaration := ⟨parentKey, "items.rb", 2, 1⟩
private def trayOld : Declaration := ⟨trayKey, "items.rb", 4, 1⟩
private def trayNew : Declaration := ⟨trayKey, "items.rb", 5, 1⟩

-- Inheritance is disabled. The definition in Tray does not
-- participate in the query for Parent even though both names agree.
example : direct [parentSite, trayNew] parentKey = direct [parentSite] parentKey :=
  direct_ignores_unrelated [parentSite] [trayNew] parentKey (by decide)

example : observe [parentSite, trayOld] parentKey (fun _ => before changed) =
    observe [parentSite, trayNew] parentKey (fun _ => after changed) :=
  direct_transport_preserves_location _ _ _ _ _ changed parentSite parentSite
    (by decide) (by decide) rfl rfl rfl (by decide) (by decide)

example : observe [parentSite, trayOld] trayKey (fun _ => before changed) = some ("items.rb", 3) ∧
    observe [parentSite, trayNew] trayKey (fun _ => after changed) = some ("items.rb", 4) := by decide

example : direct [parentSite] trayKey = .missing := by decide
example : direct [trayOld, trayNew] trayKey = .ambiguous := by decide

-- Mixin lookup: prepending a module to an ancestor splits `const_get`
-- (picks Mixin) from `const_source_location` (picks Parent), whereas
-- including a module on the receiver agrees on Mixin.
private def mixinKey : Query := ⟨"Mixin", "MARKER"⟩
private def mixinSite : Declaration := ⟨mixinKey, "items.rb", 0, 1⟩
private def mixinInventory : List Declaration := [mixinSite, parentSite]

example :
    inherited mixinInventory (constGetOrder [⟨"Child", [], []⟩, ⟨"Parent", ["Mixin"], []⟩]) "MARKER" =
      .found mixinSite ∧
    inherited mixinInventory (sourceLocationOrder [⟨"Child", [], []⟩, ⟨"Parent", ["Mixin"], []⟩]) "MARKER" =
      .found parentSite ∧
    inherited mixinInventory (constGetOrder [⟨"Child", [], []⟩, ⟨"Parent", ["Mixin"], []⟩]) "MARKER" ≠
      inherited mixinInventory (sourceLocationOrder [⟨"Child", [], []⟩, ⟨"Parent", ["Mixin"], []⟩]) "MARKER" :=
  ancestor_prepend_diverges mixinInventory "Child" "Parent" "Mixin" "MARKER" mixinSite parentSite
    (by decide) (by decide) (by decide) (by decide)

example :
    inherited mixinInventory (constGetOrder [⟨"Child", [], ["Mixin"]⟩, ⟨"Parent", [], []⟩]) "MARKER" =
      .found mixinSite ∧
    inherited mixinInventory (sourceLocationOrder [⟨"Child", [], ["Mixin"]⟩, ⟨"Parent", [], []⟩]) "MARKER" =
      .found mixinSite :=
  receiver_include_agrees mixinInventory "Child" "Parent" "Mixin" "MARKER" mixinSite
    (by decide) (by decide)

example :
    constGetOrder [⟨"Child", ["Mixin"], []⟩, ⟨"Parent", [], ["Other"]⟩] =
      sourceLocationOrder [⟨"Child", ["Mixin"], []⟩, ⟨"Parent", [], ["Other"]⟩] :=
  no_ancestor_prepends_orders_agree ⟨"Child", ["Mixin"], []⟩ [⟨"Parent", [], ["Other"]⟩]
    (by decide)
