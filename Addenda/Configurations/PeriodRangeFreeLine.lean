module

public import Addenda.Configurations.PeriodRangeBlock

/-!
# The progression contributes precisely one free parameter
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}
variable {η : ℕ → ι}
variable {X : S ⊕ Fin L → ℝ} {α : ℝ}

theorem right_linear (hs : seed S d) {Y : ↥S ⊕ Fin (L+1) → ℝ}
    (hy : Y∈space (origin hs (L+1)) (block S d (L+1) α)) (i : Fin (L+1)) :
    Y (.inr i)=(i.val+1:ℝ)*Y (.inr 0) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h := hy.2 (.inr i.succ) (origin hs _) (.inr i.castSucc) (.inr 0) 0 (by decide)
      (by rw [row_zero,right,right,right];simp;ring)
    rw [hy.1,ih] at h
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at h ⊢
    push_cast at h
    linarith

theorem rigid_block (hs : seed S d) (α : ℝ) : dim (origin hs 0) (block S d 0 α)=0 := by
  have he : space (origin hs 0) (block S d 0 α)=⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    ext x
    rcases x with j|j
    · exact left_zero hs hy j
    exact Fin.elim0 j
  rw [dim,he,finrank_bot]

theorem moving_block (hs : seed S d)
    (hh : good (initialPos S d (L+1)) (speed S (L+1)) α) :
    dim (origin hs (L+1)) (block S d (L+1) α)=1 := by
  let W := space (origin hs (L+1)) (block S d (L+1) α)
  let F : W →ₗ[ℝ] ℝ := {
    toFun := fun x => x.val (.inr 0)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hb : Function.Bijective F := by
    constructor
    · intro x y he
      change x.val (.inr 0)=y.val (.inr 0) at he
      apply Subtype.ext
      ext j
      rcases j with j|j
      · rw [left_zero hs x.property,left_zero hs y.property]
      rw [right_linear hs x.property,right_linear hs y.property,he]
    intro r
    refine ⟨⟨_,W.smul_mem r (speed_in hs hh)⟩,?_⟩
    change (r • speed S (L+1)) (.inr 0)=r
    simp [speed]
  exact (LinearEquiv.ofBijective F hb).finrank_eq.trans (Module.finrank_self ℝ)

end PeriodRange

end Directions
