import Rbs.ReaderSwap

namespace SingleEntryProof
open Rbs.ReaderSwap

-- before SHA-256 1c342d9ac7c63658365b75a2f2dbd938053019d9a0a9479d53cb3c4224bb6cbe
-- after SHA-256 3f4315afe731a358f938c81348a75e7f41ccd6487cd8a9c81fd1869c9f308c1d
-- record SHA-256 70769983589e8daad482840bee60481c49faec88cc161e8ee08abb784b5ead5f

namespace ModuleAliasEntry
def original := ("::RBS::TypeName", "::RBS::AST::Declarations::ModuleAlias | ::RBS::AST::Ruby::Declarations::ClassModuleAliasDecl")
def edited := ("::RBS::AST::Declarations::ModuleAlias | ::RBS::AST::Ruby::Declarations::ClassModuleAliasDecl", "::RBS::TypeName")
theorem compatible : possible original edited = [true] := by decide +kernel
theorem concrete : Preserves "::RBS::Environment::SingleEntry" "N" "D" original edited :=
  (possible_preserves_iff _ _ _ (by decide) ..).mpr (by decide +kernel)
def moved := true
theorem recorded : applyEdit moved original = edited := by decide +kernel
theorem operation (T : Type) (args : T × T) :
    Preserves "::RBS::Environment::SingleEntry" "N" "D" args (applyEdit moved args) :=
  (universal_iff _ _ _ (by decide) moved).mpr (by decide +kernel) T args
end ModuleAliasEntry

namespace ClassAliasEntry
def original := ("::RBS::TypeName", "::RBS::AST::Declarations::ClassAlias | ::RBS::AST::Ruby::Declarations::ClassModuleAliasDecl")
def edited := ("::RBS::AST::Declarations::ClassAlias | ::RBS::AST::Ruby::Declarations::ClassModuleAliasDecl", "::RBS::TypeName")
theorem compatible : possible original edited = [true] := by decide +kernel
theorem concrete : Preserves "::RBS::Environment::SingleEntry" "N" "D" original edited :=
  (possible_preserves_iff _ _ _ (by decide) ..).mpr (by decide +kernel)
def moved := true
theorem recorded : applyEdit moved original = edited := by decide +kernel
theorem operation (T : Type) (args : T × T) :
    Preserves "::RBS::Environment::SingleEntry" "N" "D" args (applyEdit moved args) :=
  (universal_iff _ _ _ (by decide) moved).mpr (by decide +kernel) T args
end ClassAliasEntry

namespace InterfaceEntry
def original := ("::RBS::TypeName", "::RBS::AST::Declarations::Interface")
def edited := ("::RBS::AST::Declarations::Interface", "::RBS::TypeName")
theorem compatible : possible original edited = [true] := by decide +kernel
theorem concrete : Preserves "::RBS::Environment::SingleEntry" "N" "D" original edited :=
  (possible_preserves_iff _ _ _ (by decide) ..).mpr (by decide +kernel)
def moved := true
theorem recorded : applyEdit moved original = edited := by decide +kernel
theorem operation (T : Type) (args : T × T) :
    Preserves "::RBS::Environment::SingleEntry" "N" "D" args (applyEdit moved args) :=
  (universal_iff _ _ _ (by decide) moved).mpr (by decide +kernel) T args
end InterfaceEntry

namespace TypeAliasEntry
def original := ("::RBS::TypeName", "::RBS::AST::Declarations::TypeAlias")
def edited := ("::RBS::AST::Declarations::TypeAlias", "::RBS::TypeName")
theorem compatible : possible original edited = [true] := by decide +kernel
theorem concrete : Preserves "::RBS::Environment::SingleEntry" "N" "D" original edited :=
  (possible_preserves_iff _ _ _ (by decide) ..).mpr (by decide +kernel)
def moved := true
theorem recorded : applyEdit moved original = edited := by decide +kernel
theorem operation (T : Type) (args : T × T) :
    Preserves "::RBS::Environment::SingleEntry" "N" "D" args (applyEdit moved args) :=
  (universal_iff _ _ _ (by decide) moved).mpr (by decide +kernel) T args
end TypeAliasEntry

namespace ConstantEntry
def original := ("::RBS::TypeName", "::RBS::AST::Declarations::Constant | ::RBS::AST::Ruby::Declarations::ConstantDecl")
def edited := ("::RBS::AST::Declarations::Constant | ::RBS::AST::Ruby::Declarations::ConstantDecl", "::RBS::TypeName")
theorem compatible : possible original edited = [true] := by decide +kernel
theorem concrete : Preserves "::RBS::Environment::SingleEntry" "N" "D" original edited :=
  (possible_preserves_iff _ _ _ (by decide) ..).mpr (by decide +kernel)
def moved := true
theorem recorded : applyEdit moved original = edited := by decide +kernel
theorem operation (T : Type) (args : T × T) :
    Preserves "::RBS::Environment::SingleEntry" "N" "D" args (applyEdit moved args) :=
  (universal_iff _ _ _ (by decide) moved).mpr (by decide +kernel) T args
end ConstantEntry

namespace GlobalEntry
def original := ("::Symbol", "::RBS::AST::Declarations::Global")
def edited := ("::RBS::AST::Declarations::Global", "::Symbol")
theorem compatible : possible original edited = [true] := by decide +kernel
theorem concrete : Preserves "::RBS::Environment::SingleEntry" "N" "D" original edited :=
  (possible_preserves_iff _ _ _ (by decide) ..).mpr (by decide +kernel)
def moved := true
theorem recorded : applyEdit moved original = edited := by decide +kernel
theorem operation (T : Type) (args : T × T) :
    Preserves "::RBS::Environment::SingleEntry" "N" "D" args (applyEdit moved args) :=
  (universal_iff _ _ _ (by decide) moved).mpr (by decide +kernel) T args
end GlobalEntry

end SingleEntryProof
