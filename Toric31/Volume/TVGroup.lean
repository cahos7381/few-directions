/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.ToricPositive
public import Toric31.ToricUniqueness
public import Toric31.Coordinates.ToricSaturation
public import Toric31.ToricExponentSupport

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Shape Spike
open scoped Pointwise Topology

variable {d n m f N : ℕ} {B : Finset (Grid d)} {i : Fin d}
variable {q p : Fin d → ℂ} {x y τ : ℂ} {L U : Finset ℂ}

theorem enumerate (h₁ : 1∈L) (hc : L.card=d+1) (hL : ∀ x∈L,x≠0) :
    ∃ p : Fin d → ℂ, (∀ i,p i≠0) ∧ ∀ x∈L,x=1 ∨ ∃ i,p i=x := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (L.erase 1) = d by
    rw [Fintype.card_coe,card_erase_of_mem h₁,hc,Nat.add_sub_cancel])).symm
  refine ⟨fun i => (e i).val,fun i => hL _ (mem_of_mem_erase (e i).property),?_⟩
  intro x hx
  by_cases h : x=1
  · exact Or.inl h
  exact Or.inr ⟨e.symm ⟨x,mem_erase.mpr ⟨h,hx⟩⟩,by simp⟩


theorem group_word (he : ∀ x∈L,x=1 ∨ ∃ i,p i=x)
    (hx : x∈generated L) (hp : ∀ i,p i ≠ 0) : ∃ a : Grid d, x=mono p a := by
  have hu (y : ℂ) (hy : y∈L) : ∃ a : Grid d,y=mono p a := by
    rcases he _ hy with rfl|⟨i,rfl⟩
    · exact ⟨0,(Basis.mono_zero _).symm⟩
    refine ⟨unit i,?_⟩
    unfold mono unit
    rw [prod_eq_single i]
    · simp
    · intro j _ h; simp [h]
    simp
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with hy|hy
    · exact hu y hy
    obtain ⟨b,hb⟩ := hu _ (Set.mem_inv.mp hy)
    exact ⟨-b,by rw [Basis.mono_neg,←hb,inv_inv]⟩
  | one => exact ⟨0,(Basis.mono_zero _).symm⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨b,rfl⟩ := hz
    exact ⟨a+b,by simp only [mono,Pi.add_apply,zpow_add₀ (hp _),prod_mul_distrib]⟩

end Toric.Volume

end ComplexGap


end Directions.Critical
