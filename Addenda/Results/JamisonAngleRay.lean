module

public import Addenda.Angles.AngleRayMany

/-!
# A sharp rigidity cutoff and a two-witness test for unrestricted circular types
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open AngleGrid AngleRay Cardinal
variable {ι : Type} {a : ι} {f : ι → ℝ}

theorem jamison_fixed_mesh [Fintype ι] (hf : AngleGrid.normalized a f)
    (hh : ¬mobile a f) :
    ∃ N : ℕ,0<N ∧ N≤2^(Fintype.card ι-1) ∧ ∃ z,f=fractions N z := AngleRay.fixed hf hh

theorem jamison_binary_mesh (n : ℕ) :
    ∃ f : Fin (n+1) → ℝ,AngleGrid.normalized 0 f ∧ Function.Injective f ∧
      ¬mobile 0 f ∧ IsLeast (meshes 0 f) (2^n) :=
  ⟨_,ladder_normal n,ladder_inj n,ladder_fixed n,ladder_least n⟩

theorem jamison_two_meshes [Fintype ι] (hf : AngleGrid.normalized a f) :
    mobile a f ↔ doubleGrid a f (Fintype.card ι*2^(Fintype.card ι-1))
      ((Fintype.card ι+1)*2^(Fintype.card ι-1)) := by
  rw [←second_eq]
  exact mobile_iff hf

theorem jamison_irrational_table [Fintype ι] (hf : AngleGrid.normalized a f) :
    mobile a f ↔ ∃ g,AngleGrid.normalized a g ∧ ordered f g ∧ ∃ i,g i∉lattice :=
  mobile_free hf

theorem jamison_continuum_values (hf : AngleGrid.normalized a f) (h : mobile a f) :
    ∃ i,Cardinal.mk (values a f i)=𝔠 := h.many hf

end Directions
