/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Phases.MPInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Elementary finite means. A uniform bound survives averaging, as
do the absolute change under a permutation and the positive deficit. -/

variable {ι α : Type*} [Fintype ι] [Nonempty ι] {X : Finset α} {R M : ℝ}

def mean (f : ι → ℝ) := (∑ i,f i)/(Fintype.card ι:ℝ)

namespace mean

theorem size (ι : Type*) [Fintype ι] [Nonempty ι] : (0:ℝ)<Fintype.card ι :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem nonnegative {f : ι → ℝ} (h : ∀ i, 0≤f i) : 0≤mean f :=
  div_nonneg (sum_nonneg fun _ _ => h _) (size ι).le

omit [Nonempty ι] in
theorem permute (E : Equiv.Perm ι) (f : ι → ℝ) : mean (fun i => f (E i))=mean f := by
  rw [mean,mean,Equiv.sum_comp E f]

omit [Nonempty ι] in
theorem comm (X : Finset α) (f : ι → α → ℝ) :
    ∑ x∈X, mean (fun i => f i x)=mean (fun i => ∑ x∈X, f i x) := by
  simp only [mean,←sum_div,sum_comm (s:=X)]

omit [Nonempty ι] in
theorem sub (f g : ι → ℝ) : mean f-mean g=mean (fun i => f i-g i) := by
  simp only [mean,div_sub_div_same,sum_sub_distrib]

theorem constant (M : ℝ) : mean (fun _ : ι => M)=M := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (size ι).ne']

theorem mono {f g : ι → ℝ} (h : ∀ i, f i≤g i) : mean f≤mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (size ι).le

theorem bound {f : ι → ℝ} (h : ∀ i, f i≤R) : mean f≤R :=
  (mono (g:=fun _ => R) h).trans_eq (constant _)

theorem change (E : Equiv.Perm ι) (f g : ι → α → ℝ)
    (h : ∀ i, ∑ x∈X, |f (E i) x-g i x| ≤ R) :
    ∑ x∈X, |mean (fun i => f i x)-mean (fun i => g i x)| ≤ R := by
  refine (sum_le_sum (g:=fun x => mean (fun i => |f (E i) x-g i x|)) fun x _ => ?_).trans ?_
  · rw [←permute E (fun i => f i x),sub,mean,abs_div,abs_of_pos (size ι)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (size ι).le
  rw [comm X (fun i x => |f (E i) x-g i x|)]
  exact bound h

theorem deficit (f : ι → α → ℝ)
    (h : ∀ i, ∑ x∈X, max (M-f i x) 0 ≤ R) :
    ∑ x∈X, max (M-mean (fun i => f i x)) 0 ≤ R := by
  refine (sum_le_sum (g:=fun x => mean (fun i => max (M-f i x) 0)) fun x _ => ?_).trans ?_
  · apply max_le _ (nonnegative fun _ => le_max_right ..)
    rw [←constant (ι:=ι) M,sub,constant]
    exact mono fun _ => le_max_left ..
  rw [comm X (fun i x => max (M-f i x) 0)]
  exact bound h

end mean

end Directions.Critical.ComplexGap.Mixed.Neigh
