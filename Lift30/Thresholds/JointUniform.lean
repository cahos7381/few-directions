/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointProfile
/-!
# Uniform profiles for every convergent sequence of first heights
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

local notation "A" => scale

theorem degree_mono {m : ℕ} (hm : m≤M) (hf : HasBudget FieldCount n m (degree n m)) :
    degree n M≤degree n m := by
  apply Nat.sInf_le (s:={d | HasBudget FieldCount n M d})
  obtain ⟨K,hK,hd,u,hu,hc⟩ := hf
  exact ⟨K,hK,hd,u,hu.trans hm,hc⟩

theorem tail_bound (h₀ : Five) (hk : 0<k) {ε : ℝ} (hε : 1/(k:ℝ)<ε) :
    ∀ᶠ t : ℕ in atTop, ∀ q : ℕ, k+1≤q → Z q t<ε := by
  have hp := scale_pos
  have ha := edge_one (show 0<k+1 by omega)
  have hb := edge_less (show 0<k+1 by omega)
  have hh : level k < ε*A := by
    rw [level_formula]
    simpa only [div_eq_mul_inv,one_mul,mul_comm A ε] using mul_lt_mul_of_pos_left hε hp
  obtain ⟨N,hN⟩ := h₀.uniform_degree
  have hu := (law h₀ ha hb).upper hk (edge_mono hk) hh
  have h : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, k+1 ≤ q → scaledDegree (edge q) n < ε*A := by
    filter_upwards [hu,eventually_ge_atTop N,loglog_atTop.eventually
      (eventually_ge_atTop 0)] with n hn hl hL
    intro q hq
    have hs := (hN n _ hl (fit ha)).2.2.1.1
    have he : edge (k+1) ≤ edge q := by
      unfold edge
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast hq)) _
    have hd : Arithmetic.budget (edge (k+1)) n ≤ Arithmetic.budget (edge q) n :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
    have hv : scaledDegree (edge (k+1)) n < ε*A := hn
    apply lt_of_le_of_lt _ hv
    unfold scaledDegree
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (degree_mono hd hs)) hL) (Nat.cast_nonneg _)
  obtain ⟨L,hL⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop L] with t ht
  intro q hq
  exact (div_lt_iff₀ hp).mpr
    (hL (q*t) (ht.trans (Nat.le_mul_of_pos_left t (by omega))) q hq)

theorem profile_bounds {q k : ℕ} (hx : 0 ≤ x) (hk : 0 < k) (hq : k+1 ≤ q) :
    0 ≤ profile x q ∧ profile x q ≤ 1/(k:ℝ) := by
  have he : (k:ℝ) ≤ (q:ℝ)-1 := by
    have h' : (k:ℝ) + 1 ≤ q := by exact_mod_cast hq
    linarith
  have hp : 0 < (q:ℝ)-1 := lt_of_lt_of_le (by positivity) he
  exact ⟨le_min (by positivity) (by positivity),
    (min_le_left _ _).trans (one_div_le_one_div_of_le (by positivity) he)⟩

theorem nonnegative : ∀ᶠ t : ℕ in atTop, ∀ q : ℕ, 2≤q → 0≤Z q t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (loglog_atTop.eventually (eventually_ge_atTop 0))
  filter_upwards [eventually_ge_atTop N] with t ht
  intro q hq
  have he : 0≤loglog (q*t) := hN _ (ht.trans (Nat.le_mul_of_pos_left t (by omega)))
  unfold Z scaledDegree
  have hp := scale_pos
  positivity

theorem single_error (h₀ : Five) {q : ℕ} (hq : 2 ≤ q) :
    close (Z q) (fun t => profile (Z 2 t) q) := by
  obtain ⟨k,rfl⟩ : ∃ k, q=k+1 := ⟨q-1,by omega⟩
  have h : ∀ z, nextValue 1 k z = profile z (k+1) := by
    intro z
    unfold nextValue profile
    push_cast
    rw [add_sub_cancel_right]
  simp_rw [← h]
  exact linkage h₀ (by decide : 0<1) (by omega : 1 ≤ k)

/-- Uniform control in absolute height, including q that vary with t. -/
theorem uniform_law (h₀ : Five) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ q : ℕ, 2 ≤ q →
      |Z q t - profile (Z 2 t) q| < ε := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  let k := m+1
  have hk : 0 < k := Nat.succ_pos m
  have h₁ : 1/(k:ℝ) < ε := by simpa only [k,Nat.cast_add,Nat.cast_one] using hm
  have h₂ : ∀ᶠ t : ℕ in atTop, ∀ q ∈ Finset.Icc 2 k,
      |Z q t - profile (Z 2 t) q| < ε := by
    rw [eventually_all_finset]
    intro q hq
    have he := single_error h₀ (Finset.mem_Icc.mp hq).1
    rw [close, Metric.tendsto_nhds] at he
    simpa only [Real.dist_eq,sub_zero] using he ε hε
  filter_upwards [h₂,tail_bound h₀ hk h₁,nonnegative] with t ht hu hv
  intro q hq
  by_cases h : q ≤ k
  · exact ht q (Finset.mem_Icc.mpr ⟨hq,h⟩)
  obtain ⟨hl,hh⟩ := profile_bounds (hv 2 le_rfl) hk (show k+1≤q by omega)
  rw [abs_lt]
  constructor <;> linarith [hv q hq,hu q (by omega)]

/-- All orders use the same sequence, which may have repetitions. -/
theorem uniform_along (h₀ : Five) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (h : Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ i : ℕ in atTop, ∀ q : ℕ, 2≤q →
      |Z q (s i) - profile x q| < ε := by
  intro ε hε
  have hu := hs.eventually (uniform_law h₀ (half_pos hε))
  have he := Metric.tendsto_nhds.mp h (ε/2) (half_pos hε)
  filter_upwards [hu, he] with i hi hv
  intro q hq
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  change dist (Z 2 (s i)) x < ε/2 at hv
  rw [Real.dist_eq] at hv
  have hh : |profile (Z 2 (s i)) q - profile x q| < ε/2 := by
    unfold profile
    apply lt_of_le_of_lt (abs_min_sub_min_le_max ..)
    apply max_lt (by simpa using half_pos hε)
    rw [← sub_div, ← mul_sub, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg (show (0:ℝ) ≤ (q:ℝ) from Nat.cast_nonneg q)]
    exact (div_lt_iff₀ (by linarith : 0<(q:ℝ))).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hq' hε.le])
  exact lt_of_le_of_lt (abs_sub_le _ (profile (Z 2 (s i)) q) _) (by linarith [hi q hq])

theorem uniform_subsequence (h₀ : Five) (hx : x∈Set.Icc (1/2:ℝ) 1) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ i : ℕ in atTop, ∀ q : ℕ, 2≤q →
        |Z q (s i) - profile x q| < ε := by
  obtain ⟨s,hs,h⟩ := first_limit.mpr hx
  exact ⟨s,hs,h,uniform_along h₀ hs.tendsto_atTop h⟩

theorem varying_order (h₀ : Five) {s r : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hr : Tendsto r atTop atTop) : Tendsto (fun i => Z (r i) (s i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  have hp : 1/((m+1:ℕ):ℝ)<ε := by simpa only [Nat.cast_add,Nat.cast_one] using hm
  filter_upwards [hs.eventually (tail_bound h₀ (Nat.succ_pos m) hp),
    hs.eventually nonnegative,hr.eventually (eventually_ge_atTop (m+1+1))] with i hi he hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (he _ (by omega))]
  exact hi _ hh

end Directions.BandGap.Lift.Drop.Joint

