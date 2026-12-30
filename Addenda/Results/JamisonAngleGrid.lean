module

public import Addenda.Angles.AngleGridMinimum

/-!
# Two-sided bounds of order n times two to the n for circular pair order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open AngleGrid
variable {ι : Type} [Fintype ι] {a : ι} {f g : ι → ℝ}

omit [Fintype ι] in
theorem jamison_circular_pair_lift (hf : normalized a f) (hg : normalized a g) :
    ordered f g ↔ ∀ i j k l (t : ℤ), f i+f j≤f k+f l+t ↔ g i+g j≤g k+g l+t :=
  ⟨fun h => h.all hf hg,fun h => (ordered.iff_compare hf hg).mpr
    (fun i j k l t _ => h i j k l t)⟩

theorem jamison_circular_mesh (hf : normalized a f) :
    ∃ N∈meshes a f, N≤Fintype.card ι * 2^(Fintype.card ι-1) := by
  obtain ⟨N,hN,hb,hz⟩ := finite_model hf
  exact ⟨N,⟨hN,hz⟩,hb⟩

theorem jamison_circular_obstruction (hn : 0<n) :
    ∃ (a : Fin n) (f : Fin n → ℝ), normalized a f ∧ Function.Injective f ∧
      IsLeast (meshes a f) (demand n) ∧
      9*(demand n:ℤ)=(3*(n:ℤ)+1)*2^n-(-1:ℤ)^n :=
  ⟨_,_,hard_normal hn,hard_injective hn,hard_least hn,demand_closed n⟩

theorem jamison_worst_mesh (hn : 0<n) :
    ∃ K, IsLeast (enough n) K ∧ n*2^n<3*demand n ∧ demand n≤K ∧ K≤n*2^(n-1) := by
  obtain ⟨K,hl,h₁,h₂⟩ := least_bound hn
  exact ⟨K,hl,demand_cost hn,h₁,h₂⟩

end Directions
