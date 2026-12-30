module

public import Addenda.Angles.AngleFlatMove

/-!
# A free group of labelled angles added to a fixed dyadic chain
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d b N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
variable {i₁ i₂ i₃ i₄ : Fin (n+1)} {t : ℤ}
  {f g : Fin (n+1) → ℝ} {u v w : Fin (n+1) → ℤ}

theorem fresh_inj {α : ℝ} (hi : Function.Injective f) (ha : α∉avoid f i) :
    Function.Injective (Function.update f i.succ α) := by
  have hw (j) : α≠f j := fun h =>
    ha (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h.symm⟩))
  intro j k he
  by_cases hj : j=i.succ
  · by_cases hk : k=i.succ
    · exact hj.trans hk.symm
    rw [hj,Function.update_self,Function.update_of_ne hk] at he
    exact False.elim (hw k he)
  by_cases hk : k=i.succ
  · rw [hk,Function.update_self,Function.update_of_ne hj] at he
    exact False.elim (hw j he.symm)
  rw [Function.update_of_ne hj,Function.update_of_ne hk] at he
  exact hi he

theorem fresh_normal {α : ℝ} (hf : AngleGrid.normalized 0 f) (ha : α∈Set.Ioo (0:ℝ) 1) :
    AngleGrid.normalized 0 (Function.update f i.succ α) := by
  refine ⟨by rw [Function.update_of_ne (Fin.succ_ne_zero i).symm,hf.1],fun j => ?_⟩
  by_cases h : j=i.succ
  · rw [h,Function.update_self];exact ⟨ha.1.le,ha.2⟩
  rw [Function.update_of_ne h]
  exact hf.2 j

theorem chosen (s : Finset (Fin n)) :
    ∃ f : Fin (n+1) → ℝ, AngleGrid.normalized 0 f ∧ Function.Injective f ∧
      skip s f ∧ ∀ i∉s,f (Fin.succ i)=ladder i.succ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨ladder,ladder_normal n,ladder_inj n,by simp [skip],fun _ _ => rfl⟩
  | @insert i s _ ih =>
    obtain ⟨f,hf,hg,hs,he⟩ := ih
    obtain ⟨α,ha,hb⟩ := (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).exists_notMem_finset (avoid f i)
    refine ⟨_,fresh_normal hf ha,fresh_inj hg hb,hs.insert hb,fun j hj => ?_⟩
    obtain ⟨hn,hj'⟩ := not_or.mp (mt mem_insert.mpr hj)
    rw [Function.update_of_ne ((Fin.succ_injective n).ne hn),he j hj']

end AngleFlat

end Directions
