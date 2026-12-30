module

public import Lift30.Background.Supports.RootLatticesLine

/-!
# The two and three dimensional weight lists
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover Multiplicative
variable {r p : ℕ} {L : AddSubgroup (Grid r)} {K : Type*} [AddCommGroup K]
  {W : Type*} [AddCommGroup W] {v : Grid r} {i j : Fin r}
def rows2 : Finset (ZMod 5) := {2,3}
def rows3 : Finset (ZMod 13 × ZMod 13) :=
  {(3,4),(3,9),(10,4),(10,9),(4,3),(4,10),(9,3),(9,10)}

def weigh2 (a : ZMod 5) : Fin 2 → ZMod 5 := ![1,a]
def weigh3 (a : ZMod 13 × ZMod 13) : Fin 3 → ZMod 13 := ![1,a.1,a.2]

theorem check2 : ∀ a, (restricted (values (weigh2 a))).card=5 ↔ a∈rows2 := by
  decide +kernel

theorem check3 : ∀ a, (restricted (values (weigh3 a))).card=13 ↔ a∈rows3 := by
  decide +kernel

theorem rows2_size : rows2.card=2 := by decide +kernel
theorem rows3_size : rows3.card=8 := by decide +kernel

theorem tiling2 {L : AddSubgroup (Grid 2)} :
    Tiling L ↔ ∃ a∈rows2, L=lattice (weigh2 a) := by
  constructor
  · intro f
    obtain ⟨w,hw,he,hc⟩ := f.prime_weights le_rfl Nat.prime_five (by decide) 0
    have hh : w=weigh2 (w 1) := by
      funext i
      fin_cases i
      · exact hw
      rfl
    exact ⟨w 1,(check2 _).mp (by rwa [←hh]),by rwa [←hh]⟩
  rintro ⟨a,ha,rfl⟩
  exact builds (by decide) _ (by rw [ZMod.card]) (by rw [ZMod.card];exact (check2 _).mpr ha)

theorem tiling3 {L : AddSubgroup (Grid 3)} :
    Tiling L ↔ ∃ a∈rows3, L=lattice (weigh3 a) := by
  constructor
  · intro f
    obtain ⟨w,hw,he,hc⟩ := f.prime_weights (by decide) (p:=13) (by decide) (by decide) 0
    have hh : w=weigh3 (w 1,w 2) := by
      funext i
      fin_cases i
      · exact hw
      · rfl
      rfl
    rw [hh] at he hc
    exact ⟨(w 1,w 2),(check3 (w 1,w 2)).mp hc,he⟩
  rintro ⟨a,ha,rfl⟩
  exact builds (by decide) (weigh3 a) (by rw [ZMod.card])
    (by rw [ZMod.card];exact (check3 a).mpr ha)

end Shell

end Directions
