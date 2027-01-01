/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Boundary.IsoFinite
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Lattice
open Real
open scoped Pointwise Topology
variable {d m n k : ℕ} {a b c x y z t : ℝ}

variable {B X : Finset (Grid d)} {κ : ℝ}

/-- Only a lower bound for a subsequential leading coefficient is needed. -/
def UpperGrowth (B : Finset (Grid d)) (κ : ℝ) : Prop :=
  ∀ u : ℝ, u < κ → ∃ᶠ n : ℕ in atTop, u*(n:ℝ)^d ≤ ((n • B).card:ℝ)

theorem upperGrowth_of_tendsto
    (h : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ)) :
    UpperGrowth B κ := by
  intro u hu
  apply Eventually.frequently
  filter_upwards [h.eventually_const_lt hu, eventually_gt_atTop 0] with n hn hp
  exact (le_div_iff₀ (by positivity)).mp hn.le

theorem root_top (hd : 0 < d) :
    Tendsto (fun n : ℕ => root d (n:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < (d:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop

theorem fixed_limit (hd : 0 < d) (c : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ => root d n * ((1+c/root d n)^m-1)) atTop (𝓝 (m*c)) := by
  have hz := (tendsto_const_nhds (x := c)).div_atTop (root_top hd)
  have hh := (tendsto_const_nhds (x := (1:ℝ))).add hz
  rw [add_zero] at hh
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum := ih.add ((hh.pow m).mul_const c)
    rw [one_pow, one_mul] at hsum
    rw [Nat.cast_succ, add_mul, one_mul]
    refine hsum.congr' ?_
    filter_upwards [(root_top hd).eventually_gt_atTop 0] with n hn
    have hmul : root d n * (c/root d n) = c := by field_simp
    rw [pow_succ]
    linarith only [congrArg (fun z => (1+c/root d n)^m * z) hmul]

theorem UpperGrowth.choose (hg : UpperGrowth B κ) (hd : 0 < d)
    (hκ : 0 < κ) (hc : 0 ≤ c) (hc' : c < d*root d κ) (m : ℕ) :
    ∃ n : ℕ, ((n+m:ℕ):ℝ)*c < d*root d (n • B).card := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hu : (c/(d:ℝ))^d < κ := by
    rw [mul_comm] at hc'
    have hlt := (div_lt_iff₀ hd').mpr hc'
    exact lt_of_lt_of_eq (pow_lt_pow_left₀ hlt (by positivity) hd.ne') (root_pow hd hκ.le)
  obtain ⟨u, hu, hu'⟩ := exists_between hu
  have hu₀ : 0 < u := lt_of_le_of_lt (by positivity) hu
  have hlt : c < d*root d u := by
    rw [mul_comm, ← div_lt_iff₀ hd']
    apply (pow_lt_pow_iff_left₀ (by positivity) (root_pos _ hu₀).le hd.ne').mp
    rwa [root_pow hd hu₀.le]
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hlt)
  obtain ⟨n, h₁, h₂⟩ := ((hg u hu').and_eventually
    (ht.eventually_gt_atTop (m*c))).exists
  have hh : root d u * n ≤ root d (n • B).card := by
    apply (le_root hd (mul_nonneg (root_pos _ hu₀).le (by positivity)) (by positivity)).mpr
    rw [mul_pow, root_pow hd hu₀.le]
    exact h₁
  refine ⟨n, lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hh hd'.le)⟩
  push_cast
  linarith only [h₂]

/-- Uniform estimate at large cardinalities from a single fixed power of
the generating set. -/
theorem fixed_bound (hd : 0 < d) (h₀ : 0 ∈ B) {v : Grid d}
    (hm : cube d + {v} ⊆ m • B)
    (hn : ((n+m:ℕ):ℝ)*c < d*root d (n • B).card) :
    ∃ N : ℕ, 0 < N ∧ ∀ X : Finset (Grid d), N ≤ X.card →
      c*X.card < root d X.card * (((X+B).card:ℝ) - X.card) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((fixed_limit hd c (n+m)).eventually_lt_const hn)
  refine ⟨N+1, by omega, fun X hx => ?_⟩
  have hX : X.Nonempty := card_pos.mp (by omega)
  have hx' : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr hX
  have hr := root_pos d hx'
  have hf := finite_bound hd hX h₀ hm n
  have hsmall := hN X.card (by omega)
  by_contra! hh
  have he : ratio X B ≤ 1 + c/root d X.card := by
    apply (div_le_iff₀ hx').mpr
    rw [add_mul, one_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add']
    apply (le_div_iff₀ hr).mpr
    rwa [mul_comm]
  have hu := pow_le_pow_left₀ (ratio_nonneg _ _) he (n+m)
  exact hsmall.not_ge (hf.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu 1) hr.le))

theorem UpperGrowth.large (hg : UpperGrowth B κ) (hd : 0 < d) (h₀ : 0 ∈ B)
    (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ) (hc : 0 ≤ c) (hc' : c < d*root d κ) :
    ∃ N : ℕ, 0 < N ∧ ∀ X : Finset (Grid d), N ≤ X.card →
      c*X.card < root d X.card * (((X+B).card:ℝ) - X.card) := by
  obtain ⟨m, v, _, hm⟩ := shift_into h₀ hgen (cube d)
  obtain ⟨n, hn⟩ := hg.choose hd hκ hc hc' m
  exact fixed_bound hd h₀ hm hn

theorem asymptotic (hd : 0 < d) (h₀ : 0 ∈ B)
    (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ) (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ))
    (hc : c < d*root d κ) :
    ∃ N : ℕ, 0 < N ∧ ∀ X : Finset (Grid d), N ≤ X.card →
      c*(X.card:ℝ)^(1-(d:ℝ)⁻¹) < ((X+B).card:ℝ) - X.card := by
  have hp := mul_pos (show (0:ℝ) < d by positivity) (root_pos d hκ)
  obtain ⟨N, hN, h⟩ := (upperGrowth_of_tendsto hg).large hd h₀ hgen hκ
    (le_max_right c 0) (max_lt hc hp)
  refine ⟨N, hN, fun X hx => ?_⟩
  have hx' : 0 < (X.card:ℝ) := by exact_mod_cast hN.trans_le hx
  rw [rpow_sub hx', rpow_one, ← mul_div_assoc]
  apply (div_lt_iff₀ (root_pos d hx')).mpr
  rw [mul_comm _ (root d X.card)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left c 0) hx'.le) (h X hx)

end Lattice

end ComplexGap


end Directions.Critical
