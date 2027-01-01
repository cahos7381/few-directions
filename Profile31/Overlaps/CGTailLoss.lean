/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Overlaps.CGTailReps

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Tail

/-! A weak distribution bound for horizontal fibres.
The peak controls all short fibres at once. -/

open Fibres Real

variable {A R U : Finset ℂ} {M : ℕ} {x : ℂ} {S K : ℝ}

def scale (A R : Finset ℂ) (M : ℕ) :=
  (M:ℝ)^2*((long A R M).card:ℝ)^3

structure Peak (A R : Finset ℂ) (M : ℕ) : Prop where
  pos : 1 ≤ M
  max : ∀ i : ℕ, scale A R i ≤ scale A R M

theorem scale_nonneg (A R : Finset ℂ) (M : ℕ) : 0 ≤ scale A R M := by
  unfold scale
  positivity

theorem has_peak (ha : A.Nonempty) (R : Finset ℂ) : ∃ M, Peak A R M := by
  let W := Icc 1 A.card
  have h : 1∈W := mem_Icc.mpr ⟨le_rfl,card_pos.mpr ha⟩
  obtain ⟨M,hM,hm⟩ := exists_max_image W (scale A R) ⟨_,h⟩
  refine ⟨M,(mem_Icc.mp hM).1,?_⟩
  intro i
  by_cases hi : i∈W
  · exact hm i hi
  have he : scale A R i=0 := by
    rcases i.eq_zero_or_pos with rfl|hi'
    · simp [scale]
    have hu : long A R i=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hi (mem_Icc.mpr ⟨hi',((mem_filter.mp hx).2).trans (card_le_card (cell_subset ..))⟩)
    simp [scale,hu]
  rw [he]
  exact scale_nonneg ..

def loss (S m : ℝ) : ℝ := if m ≤ S then 8+log (S/m) else 0

theorem loss_nonneg (_hs : 0 < S) (hm : 0 < K) : 0 ≤ loss S K := by
  unfold loss
  split
  next h => exact add_nonneg (by norm_num) (log_nonneg ((one_le_div hm).mpr h))
  exact le_rfl

theorem loss_compare (hs : 0 < S) (hm : 0 < K) :
    loss S K ≤ 11/8*loss (S/8) K + if S/8 < K ∧ K ≤ S then 11 else 0 := by
  have hl : log 8 ≤ 3 := by
    have h := log_pow (2:ℝ) 3
    norm_num at h
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  by_cases h₁ : K ≤ S/8
  · have he : ¬(S/8 < K ∧ K ≤ S) := fun h => h₁.not_gt h.1
    have hv : log (S/K)=log 8+log (S/8/K) := by
      rw [←log_mul (by norm_num) (by positivity)]
      congr 1
      ring
    have hx := log_nonneg ((one_le_div hm).mpr h₁)
    rw [ite_eq_right he,loss,ite_eq_left (by linarith : K ≤ S),
      loss,ite_eq_left h₁]
    linarith
  have ht := loss_nonneg (show 0 < S/8 by positivity) hm
  by_cases h₂ : K ≤ S
  · have hv : S/K ≤ 8 := (div_le_iff₀ hm).mpr (by linarith)
    have hu := log_le_log (by positivity) hv
    rw [ite_eq_left (show S/8<K ∧ K≤S from ⟨not_le.mp h₁,h₂⟩),loss,ite_eq_left h₂]
    linarith
  rw [ite_eq_right (show ¬(S/8<K ∧ K≤S) from fun h => h₂ h.2),loss,ite_eq_right h₂]
  linarith

theorem Peak.band (hm : Peak A R M) (hr : Reps A R)
    (hs : 0 < S) (hk : 0 < K) (hD : scale A R M*S ≤ K^3) :
    ((A.filter fun x => S/8 < size A horizontal x ∧ size A horizontal x ≤ S).card:ℝ) ≤
      4*K := by
  let i := ⌈S/8⌉₊
  let V := (long A R i).filter fun y => size A horizontal y ≤ S
  have hsub : (A.filter fun x => S/8 < size A horizontal x ∧ size A horizontal x ≤ S)
      ⊆ V.biUnion (cell A horizontal) := by
    intro x hx
    obtain ⟨hx,hx₁,hx₂⟩ := mem_filter.mp hx
    obtain ⟨y,hy,hxy⟩ := hr.covers x hx
    have he : size A horizontal x=size A horizontal y := by
      unfold size
      rw [same_cell A hxy]
    rw [he] at hx₁ hx₂
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hy,Nat.ceil_le.mpr hx₁.le⟩,hx₂⟩,member.mpr ⟨hx,hxy⟩⟩
  have hV : ((V.biUnion (cell A horizontal)).card:ℝ) ≤ S*(long A R i).card := by
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _x∈V, S := sum_le_sum fun _ hx => (mem_filter.mp hx).2
      _ = S*V.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hs.le
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply hV.trans
  have he : S/8 ≤ (i:ℝ) := Nat.le_ceil _
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
  calc
    _ = 64 * ((S/8)^2*((long A R i).card:ℝ)^3)*S := by ring
    _ ≤ 64 * scale A R i*S := by unfold scale;gcongr
    _ ≤ 64 * scale A R M*S := by gcongr; exact hm.max i
    _ ≤ 64 * K^3 := by linarith
    _ = _ := by ring

theorem Peak.loss_sum (hm : Peak A R M) (hr : Reps A R)
    (hs : 0 < S) (hk : 0 < K) (hD : scale A R M*S ≤ K^3) :
    ∑ x∈A, loss S (size A horizontal x) ≤ 160*K := by
  obtain ⟨r,hu⟩ := pow_unbounded_of_one_lt S (show (1:ℝ)<8 by norm_num)
  induction r generalizing S K with
  | zero =>
    rw [pow_zero] at hu
    have he (x : ℂ) (hx : x∈A) : loss S (size A horizontal x)=0 :=
      ite_eq_right (not_le.mpr (hu.trans_le (size_one _ hx)))
    rw [sum_eq_zero he]
    positivity
  | succ r ih =>
    have hu' : S/8 < 8^r := by rwa [div_lt_iff₀ (by norm_num : (0:ℝ)<8),←pow_succ]
    have hD' : scale A R M*(S/8) ≤ (K/2)^3 := by linarith
    have hl := ih (by positivity) (by positivity) hD' hu'
    have hh := hm.band hr hs hk hD
    have ht := sum_le_sum (s:=A) fun x hx => loss_compare hs (size_pos horizontal hx)
    rw [sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul] at ht
    linarith only [ht,hh,hl,hk]

theorem Peak.entropy_subset (hm : Peak A R M) (hr : Reps A R)
    (ha : A.Nonempty) (hs : 0 < S) (hU : U ⊆ A) :
    (U.card:ℝ)*log S-160*((A.card:ℝ)+scale A R M*S/(A.card:ℝ)^2) ≤
      ∑ x∈U, log (size A horizontal x) := by
  have hk : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hd := scale_nonneg A R M
  let K : ℝ := (A.card:ℝ)+scale A R M*S/(A.card:ℝ)^2
  have hx : 0 < K := by unfold K;positivity
  have hD : scale A R M*S ≤ K^3 := by
    have he : (A.card:ℝ) ≤ K := le_add_of_nonneg_right (by positivity)
    have hi : scale A R M*S/(A.card:ℝ)^2 ≤ K := le_add_of_nonneg_left hk.le
    exact ((div_le_iff₀ (by positivity)).mp hi).trans (by rw [show K^3=K*K^2 by ring];gcongr)
  have hl := hm.loss_sum hr hs hx hD
  have hu := sum_le_sum_of_subset_of_nonneg hU
    (f:=fun x => loss S (size A horizontal x)) (fun _ hx _ => loss_nonneg hs (size_pos _ hx))
  have hc (x : ℂ) (hx : x∈U) :
      log S ≤ log (size A horizontal x)+loss S (size A horizontal x) := by
    have hp := size_pos horizontal (hU hx)
    unfold loss
    split
    · rw [log_div hs.ne' hp.ne']
      linarith
    next h => exact (log_le_log hs (le_of_not_ge h)).trans (by rw [add_zero])
  have hv := sum_le_sum hc
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hv
  change _ - 160*K ≤ _
  linarith only [hl,hu,hv]

end Directions.Critical.ComplexGap.Tail
