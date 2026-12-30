/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildChimes

/-!
# A remote particle aimed at one prescribed rank in a long column
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v : ℤ → ℝ} {S : Set ℤ} {ε a b : ℝ}

theorem fills_omit {P : ℤ → Prop} (h : Fills P) (hs : S.Finite) :
    Fills fun i => P i ∧ i ∉ S := by
  intro l r hl hr
  obtain ⟨M,hM⟩ := hs.bddAbove
  filter_upwards [h l r hl hr,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((M:ℝ)/l))] with n hn hN
  obtain ⟨i,hi,hi',hp⟩ := hn
  refine ⟨i,hi,hi',hp,fun he => ?_⟩
  have hu := (div_lt_iff₀ hl).mp hN
  have hiM : M < i := by exact_mod_cast (show (M:ℝ) < i by linarith)
  exact hiM.not_ge (hM he)

theorem fills_around {P : ℤ → Prop} (hp : Fills P) (hn : Fills (fun i => P (-i)))
    (ha : a ≠ 0) (he : 0 < ε) (hs : S.Finite) :
    ∀ᶠ n : ℕ in atTop, ∃ i : ℤ, i ∉ S ∧ P i ∧ |(i:ℝ)-a*n| ≤ ε*n := by
  rcases lt_or_gt_of_ne ha with ha|ha
  · have h := fills_omit hn (hs.preimage (f := Neg.neg) neg_involutive.injective.injOn)
    filter_upwards [h (-a) (-a+ε) (by linarith) (by linarith)] with n hh
    obtain ⟨i,hi,hi',hi'',hs'⟩ := hh
    refine ⟨-i,hs',hi'',?_⟩
    rw [Int.cast_neg,abs_le]
    constructor <;> linarith
  filter_upwards [(fills_omit hp hs) a (a+ε) ha (by linarith)] with n hh
  obtain ⟨i,hi,hi',hi'',hs'⟩ := hh
  refine ⟨i,hs',hi'',abs_le.mpr ?_⟩
  constructor <;> linarith

def Square (d : Matrix) (n : ℕ) (i : ℤ) (b ε : ℝ) :=
  |(d.rank n i:ℝ)-b*n| ≤ ε*n

theorem Windows.moving (h : Windows d v v) (p : ℤ) (hb : b ≠ v p)
    (he : 0 < ε) (hs : S.Finite) :
    ∀ᶠ n : ℕ in atTop, ∃ i, i ∉ S ∧ |v i-v p| ≤ ε ∧ Square d n i b ε := by
  obtain ⟨N,hN,hN'⟩ := h p (ε/2) (half_pos he)
  filter_upwards [fills_around hN hN' (sub_ne_zero.mpr hb) (half_pos he) hs,eventually_ge_atTop N]
    with n hn hN
  obtain ⟨i,hi,⟨hv,ha⟩,hx⟩ := hn
  have hl := ha n (by simpa)
  simp only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at hl
  rw [abs_le] at hl hx
  exact ⟨i,hi,hv.trans (by linarith),abs_le.mpr (by constructor <;> linarith)⟩

theorem fixed_square (hd : AccurateHits d v) (i : ℤ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Square d n i (v i) ε := by
  have ht := (hd.drifts i).comp
    (tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite)
  filter_upwards [Metric.tendsto_nhds.mp ht ε he,eventually_gt_atTop 0] with n hn hp
  have hh : 0 < (n:ℝ) := by exact_mod_cast hp
  simp only [comp_apply,Int.cast_natCast,Real.dist_eq] at hn
  have hu := mul_le_mul_of_nonneg_right hn.le hh.le
  rwa [← abs_of_pos hh,← abs_mul,abs_of_pos hh,sub_mul,div_mul_cancel₀ _ hh.ne'] at hu

theorem Square.lt {i k : ℤ} {n : ℕ} (hi : Square d n i a ε) (hk : Square d n k b ε)
    (hn : 0 < n) (ha : a+2*ε < b) : d.rank n i < d.rank n k := by
  exact_mod_cast (show (d.rank n i:ℝ) < d.rank n k by
    linarith only [abs_le.mp hi,abs_le.mp hk,
      mul_lt_mul_of_pos_right ha (show (0:ℝ) < n by exact_mod_cast hn)])

end Directions.BandGap.Lift.Rank.Wild
