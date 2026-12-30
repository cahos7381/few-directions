/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointPrefix
/-!
# Opposite behaviours at the same limiting general-position height
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

local notation "A" => scale

theorem weight (hq : 0<q) (t : ℕ) :
    (q:ℝ) * Z q t = loglog (q*t) * price t q / (t*A) := by
  rw [z_height hq,height]
  change (q:ℝ) * (loglog (q*t) / (A * ↑(q*t:ℕ)) * ↑(price t q)) = _
  rw [Nat.cast_mul]
  have hp := scale_pos
  by_cases he : t = 0
  · simp [he]
  field_simp

/-- Strict separation holds for general-position costs themselves. -/
theorem above_threshold (h : Five) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hx : Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x))
    (hq : 2 ≤ q) (hhigh : 1/((q:ℝ)-1) < 2*x / q) :
    ∀ᶠ i in atTop, price (s i) q < price (s i) 2 := by
  have hq' : 0 < q := by omega
  have hlt : (q:ℝ) * profile x q < 2*x := by
    rw [profile,min_eq_left hhigh.le,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hhigh
  have hv := (propagate h hs hx q hq).const_mul (q:ℝ)
  have hz := hx.const_mul 2
  have ht := (mulTop (by decide : 0 < 2)).comp hs
  filter_upwards [hv.eventually_lt hz hlt,
    ht.eventually (loglog_atTop.eventually (eventually_ge_atTop 0)),
    hs.eventually (eventually_ge_atTop 2)] with i hi hL hn
  have hL' : 0 ≤ loglog (2*s i) := hL
  have hle : loglog (2*s i) ≤ loglog (q*s i) := by
    have he : (1:ℝ) < ↑(2*s i:ℕ) := by exact_mod_cast (show 1<2*s i by omega)
    exact Real.log_le_log (Real.log_pos he)
      (Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hq)))
  have hi' : (q:ℝ) * Z q (s i) < ((2:ℕ):ℝ)*Z 2 (s i) := by
    simpa only [Nat.cast_ofNat] using hi
  have hp := scale_pos
  rw [weight hq',weight (by decide),div_lt_div_iff_of_pos_right (by positivity)] at hi'
  by_contra! hn'
  exact (not_le_of_gt hi') (mul_le_mul hle (Nat.cast_le.mpr hn') (by positivity)
    (hL'.trans hle))

theorem threshold_bounds (hq : 3 ≤ q) : 1/2 < threshold q ∧ threshold q < 1 := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast hq
  rw [threshold,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)]
  constructor <;> linarith

theorem blocked_above (h : Five) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hx : Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x))
    (hq : 2 ≤ q) (hhi : threshold q < x) :
    ∀ᶠ i in atTop, blocked (s i) q := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  rw [threshold,div_lt_iff₀ (by linarith)] at hhi
  apply above_threshold h hs hx hq
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

def along (P : ℕ → Prop) (x : ℝ) : Prop :=
  ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x) ∧
    ∀ i, P (s i)

theorem diagonal {P : ℕ → Prop}
    (hh : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, y ∈ Set.Icc (1/2:ℝ) 1 ∧ |y-x| < ε ∧
      ∀ s : ℕ → ℕ, StrictMono s → Tendsto (fun i => Z 2 (s i)) atTop (𝓝 y) →
        ∀ᶠ i in atTop, P (s i)) : along P x := by
  have ht : ∀ n : ℕ, ∃ t : ℕ, n ≤ t ∧ P t ∧ dist (Z 2 t) x < 1/((n:ℝ)+1) := by
    intro n
    let ε : ℝ := 1/((n:ℝ)+1)
    have he : 0 < ε := by unfold ε; positivity
    obtain ⟨y,hy,hd,hp⟩ := hh _ (half_pos he)
    obtain ⟨s,hs,hz⟩ := first_limit.mpr hy
    obtain ⟨i,hi,hpi,hdi⟩ := ((hs.tendsto_atTop.eventually (eventually_ge_atTop n)).and
      ((hp s hs hz).and (Metric.tendsto_nhds.mp hz _ (half_pos he)))).exists
    refine ⟨s i,hi,hpi,?_⟩
    have hd' : dist y x < ε / 2 := by rwa [Real.dist_eq]
    change dist (Z 2 (s i)) y < ε / 2 at hdi
    change dist (Z 2 (s i)) x < ε
    linarith [dist_triangle (Z 2 (s i)) y x]
  choose u hu hp he using ht
  obtain ⟨s,hs,hv⟩ := strictMono_subseq_of_id_le hu
  refine ⟨u ∘ s,hv,?_,fun i => hp (s i)⟩
  refine (show Tendsto (fun i => Z 2 (u i)) atTop (𝓝 x) from ?_).comp hs.tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (Iio_mem_nhds hε)] with i hi
  exact (he i).trans hi

/-- At the boundary there is one sequence admitting simultaneous optimal
prefixes and another with a strict obstruction, at the same limiting height. -/
theorem both_at_boundary (h : Five) (hq : 3 ≤ q) :
    along (fun h => Prefix h q) (threshold q) ∧
    along (fun h => blocked h q) (threshold q) := by
  obtain ⟨hlo,hhi⟩ := threshold_bounds hq
  constructor
  · apply diagonal
    intro ε hε
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hlo (sub_lt_self (threshold q) hε))
    obtain ⟨hy₀,hy₁⟩ := max_lt_iff.mp hy
    refine ⟨y,⟨hy₀.le,hy'.le.trans hhi.le⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
    exact fun _ hs hx => prefix_below h hs.tendsto_atTop hx (by omega) hy'
  · apply diagonal
    intro ε hε
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hhi (lt_add_of_pos_right (threshold q) hε))
    obtain ⟨hy₀,hy₁⟩ := lt_min_iff.mp hy'
    refine ⟨y,⟨hlo.le.trans hy.le,hy₀.le⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
    exact fun _ hs hx => blocked_above h hs.tendsto_atTop hx (by omega) hy

theorem three_layer_boundary (h : Five) :
    along (fun h => Prefix h 3) (3/4) ∧ along (fun h => blocked h 3) (3/4) := by
  simpa [show threshold 3 = 3/4 by norm_num [threshold]] using
    (both_at_boundary h (by decide : 3 ≤ 3))

end Directions.BandGap.Lift.Drop.Joint

