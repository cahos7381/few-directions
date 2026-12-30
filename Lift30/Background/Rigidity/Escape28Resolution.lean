module

public import Lift30.Background.Rigidity.Escape28ShadowCount

/-!
# Comparing a short physical pair to a local slope window
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {S : Finset ℝ} {x y z u : ℂ}
    {B n L C K : ℕ} {d e a : ℝ} {f : ℂ → ℂ}

def region (S : Finset ℝ) (n : ℕ) (a d : ℝ) :=
  S.filter fun e => (n:ℝ)*|e-d| ≤ a

theorem region_rank (h : (n:ℝ)*|e-d| ≤ a) (hc : (region S n a d).card ≤ K) :
    Around (rank S d) K (rank S e) := by
  have h₁ : rank S e ≤ rank S d+(region S n a d).card := by
    have hs : S.filter (· < e) ⊆ S.filter (· < d) ∪ region S n a d := by
      intro t ht
      obtain ⟨ht,hl⟩ := mem_filter.mp ht
      rcases lt_or_ge t d with hu|hu
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,hu⟩)
      refine mem_union_right _ (mem_filter.mpr ⟨ht,?_⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      rw [abs_of_nonneg (sub_nonneg.mpr (hu.trans hl.le))] at h
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hl.le _) (Nat.cast_nonneg _)).trans h
    exact (card_le_card hs).trans (card_union_le ..)
  have h₂ : rank S d ≤ rank S e+(region S n a d).card := by
    have hs : S.filter (· < d) ⊆ S.filter (· < e) ∪ region S n a d := by
      intro t ht
      obtain ⟨ht,hl⟩ := mem_filter.mp ht
      rcases lt_or_ge t e with hu|hu
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,hu⟩)
      refine mem_union_right _ (mem_filter.mpr ⟨ht,?_⟩)
      rw [abs_of_neg (sub_neg.mpr hl)]
      rw [abs_of_neg (sub_neg.mpr (hu.trans_lt hl))] at h
      exact (mul_le_mul_of_nonneg_left (neg_le_neg (sub_le_sub_right hu _)) (Nat.cast_nonneg _)).trans h
    exact (card_le_card hs).trans (card_union_le ..)
  exact ⟨by omega,by omega⟩

def Near (P : Finset ℂ) (C : ℕ) (x u : ℂ) :=
  u ∈ P ∧ u ≠ x ∧ P.card*|x.re-u.re| ≤ (C:ℝ) ∧ P.card*|x.im-u.im| ≤ (C:ℝ)

def short (P : Finset ℂ) (C : ℕ) (x : ℂ) : Prop := ∃ u, Near P C x u

def mate (P : Finset ℂ) (C : ℕ) (x : ℂ) :=
  if h : short P C x then h.choose else x

theorem short.near (h : short P C x) : Near P C x (mate P C x) := by
  rw [mate,dite_eq_left h]
  exact h.choose_spec

theorem real_span (hb : 0 < B) (h : 1/(B:ℝ) ≤ |y.re-x.re|) : y.re ≠ x.re :=
  sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by positivity) h))

theorem slope_size (hb : 0 < B) (hP : Bounded P B) (hx : x ∈ P) (hz : z ∈ P)
    (ha : 1/(B:ℝ) ≤ |z.re-x.re|) :
    |slope x z| ≤ 2*(B:ℝ)^2 := by
  have hv := real_span hb ha
  have hh := readout_sub hv 1 0
  simp only [readout,level,zero_mul,sub_zero,one_mul] at hh
  have he : |slope z x| * |z.re-x.re| ≤ (B:ℝ)+B := by
    rw [← abs_mul,← hh]
    exact (abs_sub ..).trans (add_le_add (hP z hz).2 (hP x hx).2)
  rw [slope_symm]
  apply le_of_mul_le_mul_right _ (show 0 < 1/(B:ℝ) by positivity)
  apply ((mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans he).trans
  exact le_of_eq (by field_simp;ring)

def drift (B C : ℕ) := 2*B*(C+2*B^2*C)

theorem Near.drift_bound (hu : Near P C x u) (hb : 0 < B) (hP : Bounded P B)
    (hx : x ∈ P) (hz : z ∈ P) (ha : 1/(B:ℝ) ≤ |z.re-x.re|) (hn : 2*B*C ≤ P.card) :
    u ≠ z ∧ P.card*|slope u z-slope x z| ≤ (drift B C:ℝ) := by
  have hc := hu.2.2.1
  have hn' : 2*(B:ℝ)*C ≤ P.card := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have hs : |x.re-u.re| ≤ 1/(2*(B:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ hn₀
    linarith only [hn',mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(B:ℝ) by positivity)]
  have hg : 1/(2*(B:ℝ)) ≤ |u.re-z.re| := by
    rw [abs_sub_comm] at hs
    rw [abs_sub_comm u.re]
    rw [show 1/(B:ℝ) = 2*(1/(2*B:ℝ)) by field_simp] at ha
    linarith only [ha,hs,abs_sub_le z.re u.re x.re]
  have hv := sub_ne_zero.mp <| abs_pos.mp <| lt_of_lt_of_le (by positivity) hg
  refine ⟨ne_of_apply_ne _ hv,?_⟩
  have he : readout P.card (slope x z) x = readout P.card (slope x z) z := by
    rw [← sub_eq_zero,readout_sub (real_span hb ha).symm,sub_self,mul_zero,zero_mul]
  have ht : P.card*|slope u z-slope x z| * |u.re-z.re| ≤ (C:ℝ)+2*(B:ℝ)^2*C := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) P.card),← abs_mul,← abs_mul,
      ← readout_sub hv,← he,abs_sub_comm]
    unfold readout level
    rw [show (P.card:ℝ)*(x.im-slope x z*x.re)-P.card*(u.im-slope x z*u.re) =
      (P.card:ℝ)*(x.im-u.im)-slope x z*(P.card*(x.re-u.re)) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) P.card)]
    exact add_le_add hu.2.2.2 (mul_le_mul (slope_size hb hP hx hz ha) hc (by positivity) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < 1/(2*(B:ℝ)) by positivity)
  apply ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ht).trans
  unfold drift
  push_cast
  exact le_of_eq (by field_simp)

end Directions.BandGap.Escape28.Clock
