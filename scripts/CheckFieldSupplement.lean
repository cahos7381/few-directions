import Directions.FieldDegree

/-!
Paper II. Theorem 4.1 on an ellipse, Lemma 6.1 and the endpoints in §6.2.
These checks import the library as a reader would. The upper endpoint uses
the integral ellipse witnesses from §8 in place of the elementary parabola.
-/

noncomputable section
open Filter Directions Directions.Literal Directions.Arithmetic
open Directions.Arithmetic.Stair Directions.FieldDegree
open scoped Topology

namespace FieldDegreeSupplement

variable {n M q Q b : ℕ} {y α : ℝ}

/-- The ellipse version needs only the gap five. -/
theorem ellipse_minimum (hn : 5 ≤ n) (hM : n ≤ M) (hm : M + 5 ≤ 2*n) :
    ∃ h, Allowed n M h ∧ (∀ t, Allowed n M t → h.totient ≤ t.totient) ∧
      2*(h.totient/2) = h.totient ∧
      IsLeast {d | HasBudget EllipseCount n M d} (h.totient/2) := by
  obtain ⟨h, hw, hmin⟩ := Stair.minimum hM
  have hh := hw.bounds
  obtain ⟨K, hK, ha, hd⟩ := least_trace_field (by omega : 4 ≤ h)
  refine ⟨h, hw, hmin, by omega, ?_, ?_⟩
  · obtain ⟨k, hk, hl, hb⟩ := hw
    have ht : Offset n h (2*n-(2*k-1)*h) :=
      (offset_iff (by omega) (by omega)).mpr ⟨k, hk, hl, by omega⟩
    obtain ⟨P, hp, hc⟩ := ordinary_attain ha (by omega) ht
    exact ⟨K, hK, by omega, (lines P).card, by omega, P, hp, rfl⟩
  rintro d ⟨L, hL, rfl, m, hl, P, ⟨hp, _, he, _, hc⟩, hm'⟩
  obtain ⟨_, t, k, ht, hv, _, _, htk, heq, _⟩ :=
    (of_coordinates hp).ellipse_data he (by omega)
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, zero_mul] at htk
    omega
  have hw' : Allowed n M t := ⟨k, hk, by omega, by
    rw [Nat.sub_mul, one_mul, mul_assoc]
    omega⟩
  have hu := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=L); omega) hv
  have := hmin t hw'
  omega

/-- The untruncated progression limit set, including q = 1. -/
theorem ray (hq : 0 < q) (hQ : 0 < Q) :
    LimitOf (fun j : ℕ => value (q*(b+Q*j)) (b+Q*j)) y ↔ base q Q b ≤ y := by
  rw [subsequence, mapClusterPt_iff_frequently]
  constructor
  · intro hx
    by_contra! h
    obtain ⟨r, hr, hr'⟩ := exists_between h
    obtain ⟨_, h₁, h₂⟩ := ((hx (Set.Iio r) (Iio_mem_nhds hr)).and_eventually
      (lower_base hq hQ hr')).exists
    exact h₂.not_ge (le_of_lt h₁)
  intro hy s hs
  obtain ⟨a, c, ⟨ha, hc⟩, he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  exact (hit hq hQ (hy.trans_lt hc) (ha.trans hc)).mono fun _ h => he h

theorem unit_order {f : ℕ → ℕ} (hf : Law f 1) :
    ∀ᶠ n : ℕ in atTop, scaled f n = value n n := by
  filter_upwards [hf, eventually_ge_atTop 1] with n ho hn
  obtain ⟨h, hw, he, _⟩ := ho
  have hb := hw.bounds
  rw [show Arithmetic.budget 1 n = n by simp [Arithmetic.budget]] at hb
  have : h = n := by omega
  subst h
  exact scaled_eq hn hn he

theorem unit_progression (flag : Bool) (hQ : 0 < Q) :
    LimitOf (fun j : ℕ => normalized flag 1 (b+Q*j)) y ↔ base 1 Q b ≤ y := by
  have he : ∀ᶠ n : ℕ in atTop, normalized flag 1 n = value n n := by
    cases flag
    · rw [normalized_general]
      exact unit_order (lawField le_rfl (by norm_num))
    rw [normalized_convex]
    exact unit_order (lawConvex le_rfl (by norm_num))
  have ht : Tendsto (fun j : ℕ => b + Q*j) atTop atTop := by
    simpa using along (by decide : 0 < 1) hQ b
  have hc : (fun j : ℕ => normalized flag 1 (b+Q*j)) =ᶠ[atTop]
      fun j : ℕ => value (1*(b+Q*j)) (b+Q*j) := by
    filter_upwards [ht.eventually he] with j hj
    simpa only [one_mul] using hj
  rw [← ray (by decide : 0 < 1) hQ, subsequence, subsequence, MapClusterPt]
  exact iff_of_eq (congrArg (ClusterPt y) (Filter.map_congr hc))

theorem unit_limit (flag : Bool) :
    LimitOf (normalized flag 1) y ↔ Real.exp (-Real.eulerMascheroniConstant) / 2 ≤ y := by
  simpa [base_all, level] using unit_progression (b:=0) (y:=y) flag (by decide : 0 < 1)

/-- Budget at least 2n permits an actual rational realization in both classes. -/
theorem large_budget (flag : Bool) (hn : 3 ≤ n) (hM : 2*n ≤ M) :
    cost flag n M = 1 := by
  obtain ⟨P, hp, hc⟩ := Arithmetic.attain hn
  let K := (⊥ : IntermediateField ℚ ℝ)
  obtain ⟨ha, hg, _, hv, he⟩ := hp.field K
  have h : IsLeast {d | FieldDegree.Feasible flag n M d} 1 := by
    constructor
    · refine ⟨K, inferInstance, IntermediateField.finrank_bot, P, he,
        no_three_iff.mpr hg, ha, fun _ => hv, ?_⟩
      rw [card_slopes, hc, Arithmetic.minimum]
      omega
    rintro d ⟨L, hL, rfl, _⟩
    exact Module.finrank_pos (R:=ℚ) (M:=L)
  exact h.csInf_eq

theorem upper_limit (flag : Bool) (hα : 2 ≤ α) :
    Tendsto (normalized flag α) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [loglog_atTop.eventually (eventually_ge_atTop 0)] with n hn
    unfold normalized
    unfold loglog at hn
    positivity
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hc : 2*n ≤ ⌊α*n⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)
  rw [normalized, large_budget flag hn hc, Nat.cast_one, mul_one]
  exact div_le_div_of_nonneg_right
    (Real.log_le_self (Real.log_pos (by exact_mod_cast (show 1<n by omega))).le)
    (Nat.cast_nonneg _)

end FieldDegreeSupplement

#print axioms FieldDegreeSupplement.ellipse_minimum
#print axioms FieldDegreeSupplement.ray
#print axioms FieldDegreeSupplement.unit_progression
#print axioms FieldDegreeSupplement.unit_limit
#print axioms FieldDegreeSupplement.large_budget
#print axioms FieldDegreeSupplement.upper_limit
