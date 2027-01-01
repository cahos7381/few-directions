/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Overlaps.CGTailMatch

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Tail

/-! A matched horizontal fibre contributes to the entropy increment in
the new direction even when the matching is only exact modulo the flag. -/

open Fibres Real

variable {A B U : Finset ℂ} {q x y : ℂ} {d i : ℕ} {f : ℂ → ℂ}

theorem along (q : ℂ) (i : ℕ) (h : x∈horizontal) :
    q^i*x∈Fibres.axis q i := by
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m,?_⟩
  rw [←hm,zsmul_eq_mul,zsmul_eq_mul,mul_one,mul_comm]

theorem Track.higher (h : Track A B q i U f) (hx : x∈cell U horizontal y) :
    f x-q^i*y∈flag q (i+1) := by
  have h₁ := flag_mono q i (h.offset _ (member.mp hx).1)
  have h₂ := axis_sub q i (along q i (member.mp hx).2)
  rw [mul_sub] at h₂
  simpa using (flag q (i+1)).add_mem h₁ h₂

theorem Track.distinct (h : Track A B q i U f) (hq : q≠0) (hs : FreeTo q d)
    (hi : i<d) (y : ℂ) :
    (cell U horizontal y : Set ℂ).PairwiseDisjoint fun x => cell B (flag q i) (f x) := by
  intro a ha b hb hab
  apply disjoint_left.mpr
  intro z h₁ h₂
  have ht : f a-f b ∈ flag q i := by
    simpa using (flag q i).sub_mem (member.mp h₂).2 (member.mp h₁).2
  have hu : a-b∈horizontal := by
    simpa using horizontal.sub_mem (member.mp ha).2 (member.mp hb).2
  have hv : q^i*(a-b)∈flag q i := by
    have he := (flag q i).sub_mem ht ((flag q i).sub_mem
      (h.offset _ (member.mp ha).1) (h.offset _ (member.mp hb).1))
    convert he using 1
    ring
  have hw := independent hs hi _ hv (along q i hu)
  exact hab (sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ hq)))

theorem Track.sum_sizes (h : Track A B q i U f) (hq : q≠0) (hs : FreeTo q d)
    (hi : i<d) (y : ℂ) :
    ∑ x∈cell U horizontal y, size B (flag q i) (f x) ≤
      size B (flag q (i+1)) (q^i*y) := by
  unfold size
  rw [←Nat.cast_sum,←card_biUnion (h.distinct hq hs hi y)]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  refine member.mpr ⟨(member.mp hz).1,?_⟩
  simpa using (flag q (i+1)).add_mem (flag_mono q i (member.mp hz).2) (h.higher hx)

theorem Track.sum_ratios (h : Track A B q i U f) (hq : q≠0) (hs : FreeTo q d)
    (hi : i<d) (y : ℂ) :
    ∑ x∈cell U horizontal y, size B (flag q i) (f x)/size B (flag q (i+1)) (f x) ≤ 1 := by
  have he (x : ℂ) (hx : x∈cell U horizontal y) :
      size B (flag q (i+1)) (f x)=size B (flag q (i+1)) (q^i*y) := by
    unfold size
    rw [same_cell B (h.higher hx)]
  have hv : (∑ x∈cell U horizontal y, size B (flag q i) (f x)/size B (flag q (i+1)) (f x)) =
      ∑ x∈cell U horizontal y, size B (flag q i) (f x)/size B (flag q (i+1)) (q^i*y) :=
    sum_congr rfl fun x hx => by rw [he x hx]
  rw [hv,←sum_div]
  rcases (size_nonneg B (flag q (i+1)) (q^i*y)).eq_or_lt with h₀|h₀
  · rw [←h₀,div_zero];norm_num
  exact (div_le_one h₀).mpr (h.sum_sizes hq hs hi y)

theorem Track.product_sum (h : Track A B q i U f) (hq : q≠0) (hs : FreeTo q d)
    (hi : i<d) :
    ∑ x∈U, size A horizontal x * size B (flag q i) (f x)/size B (flag q (i+1)) (f x)
      ≤ (A.card:ℝ) := by
  let w (x : ℂ) := size B (flag q i) (f x)/size B (flag q (i+1)) (f x)
  have ht : (∑ x∈U, ∑ _y∈cell A horizontal x, w x) =
      ∑ y∈A, ∑ x∈cell U horizontal y, w x := by
    simp only [cell,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    have he : y-x∈horizontal ↔ x-y∈horizontal := by rw [←neg_sub x y,horizontal.neg_mem_iff]
    rw [he]
  calc
    _ = ∑ x∈U, ∑ _y∈cell A horizontal x, w x := by
      refine sum_congr rfl fun x _ => ?_
      unfold w
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc]
      rfl
    _ = _ := ht
    _ ≤ ∑ _y∈A, (1:ℝ) := sum_le_sum fun y _ => h.sum_ratios hq hs hi y
    _ = _ := by simp

def increment (B : Finset ℂ) (q : ℂ) (i : ℕ) :=
  entropy B (flag q (i+1))-entropy B (flag q i)

theorem total (B : Finset ℂ) (q : ℂ) (d : ℕ) :
    ∑ i∈range d, increment B q i ≤ (B.card:ℝ)*log B.card := by
  unfold increment
  rw [sum_range_sub (fun i => entropy B (flag q i))]
  exact (sub_le_self _ (entropy_nonnegative ..)).trans (entropy_ceiling ..)

theorem Track.gain (h : Track A B q i U f) (hq : q≠0) (hs : FreeTo q d)
    (hi : i<d) :
    (∑ x∈U, log (size A horizontal x)) - A.card ≤ increment B q i := by
  let w (y : ℂ) := log (size B (flag q (i+1)) y)-log (size B (flag q i) y)
  have hw (y : ℂ) (hy : y∈B) : 0 ≤ w y := by
    unfold w
    apply sub_nonneg.mpr
    apply log_le_log (size_pos _ hy)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    exact member.mpr ⟨(member.mp hz).1,flag_mono q i (member.mp hz).2⟩
  have hsub : U.image f ⊆ B := image_subset_iff.mpr h.into
  have hu : ∑ x∈U, w (f x) ≤ increment B q i := by
    rw [←sum_image h.injective]
    have ht := sum_le_sum_of_subset_of_nonneg hsub (f:=w) (fun _ hy _ => hw _ hy)
    simpa only [w,increment,entropy,sum_sub_distrib] using ht
  have hc (x : ℂ) (hx : x∈U) : log (size A horizontal x)-w (f x) ≤
      size A horizontal x * size B (flag q i) (f x)/size B (flag q (i+1)) (f x) := by
    have h₁ := size_pos horizontal (h.source hx)
    have h₂ := size_pos (flag q i) (h.into x hx)
    have h₃ := size_pos (flag q (i+1)) (h.into x hx)
    have he := log_le_sub_one_of_pos
      (show 0<size A horizontal x*size B (flag q i) (f x)/size B (flag q (i+1)) (f x)
        by positivity)
    rw [log_div (by positivity) h₃.ne',log_mul h₁.ne' h₂.ne'] at he
    unfold w
    linarith only [he]
  have he := (sum_le_sum hc).trans (h.product_sum hq hs hi)
  rw [sum_sub_distrib] at he
  linarith only [he,hu]

end Directions.Critical.ComplexGap.Tail
