/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexThree

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace SpokeTriple

variable (Q : SpokeTriple) {u v b : ℝ}

/-- The positive-coefficient case of a sum crossing two spokes. -/
theorem sum_left (hv : 0 < v) (hd : code (u • Q.x + v • Q.z) ∈ Q.D)
    (h : v * Q.r < u) :
    ∃ α ∈ Q.A, ∃ β ∈ Q.B, (u / v - Q.r) / Q.a = α / β := by
  have he : u • Q.x + v • Q.z = (u-v*Q.r) • Q.x + (v*Q.a) • Q.y := by
    rw [Q.eq,smul_add,smul_smul,smul_smul,mul_neg,neg_smul,sub_smul]
    abel
  rw [he] at hd
  obtain ⟨α,hα,β,hβ,hq⟩ := Q.leftGap _ _ (sub_pos.mpr h) (mul_pos hv Q.pa) hd
  refine ⟨α,hα,β,hβ,?_⟩
  rw [← hq]
  have := Q.pa
  field_simp

theorem sum_right (hu : 0 < u) (hd : code (u • Q.x + v • Q.z) ∈ Q.D)
    (h : u < v * Q.r) :
    ∃ γ ∈ Q.F, ∃ β ∈ Q.B, (v * Q.r / u - 1) / Q.a = γ / β := by
  rw [add_comm] at hd
  have ht : u * Q.rev.r < v := by
    change u * Q.r⁻¹ < v
    rwa [← div_eq_mul_inv,div_lt_iff₀ Q.pr]
  obtain ⟨γ,hγ,β,hβ,hq⟩ := Q.rev.sum_left hu hd ht
  refine ⟨γ,hγ,β,hβ,?_⟩
  rw [←hq]
  change _ = (v / u - Q.r⁻¹) / (Q.a/Q.r)
  have := Q.pa
  have := Q.pr
  field_simp

theorem sum_left_bound (hv : 0 < v) (hd : code (u • Q.x + v • Q.z) ∈ Q.D)
    (h : v * Q.r < u) : Q.a ≤ u / v - Q.r := by
  obtain ⟨α,hα,β,hβ,hq⟩ := Q.sum_left hv hd h
  have hs := (Q.center _ hβ).2.trans (Q.lower _ hα)
  have hg : 1 ≤ α / β := (one_le_div (Q.center _ hβ).1).mpr hs
  rw [←hq] at hg
  exact (one_le_div Q.pa).mp hg

theorem sum_right_bound (hu : 0 < u) (hd : code (u • Q.x + v • Q.z) ∈ Q.D)
    (h : u < v * Q.r) : Q.a ≤ v * Q.r / u - 1 := by
  obtain ⟨γ,hγ,β,hβ,hq⟩ := Q.sum_right hu hd h
  have hs := (Q.center _ hβ).2.trans (Q.upper _ hγ)
  have hg : 1 ≤ γ / β := (one_le_div (Q.center _ hβ).1).mpr hs
  rw [←hq] at hg
  exact (one_le_div Q.pa).mp hg

/-- A difference of the outer endpoint from a scaled middle point. -/
theorem diff_left (hb : b ∈ Q.B) (h : Q.a < Q.T*b) :
    ∃ α ∈ Q.A, ∃ β ∈ Q.B, Q.r / (Q.T*b-Q.a) = α / β := by
  have hd := Q.rightDiff _ hb
  have he : Q.T • (b • Q.y) - Q.z = Q.r • Q.x + (Q.T*b-Q.a) • Q.y := by
    rw [Q.eq,neg_smul,smul_smul,sub_smul]
    abel
  rw [he] at hd
  exact Q.leftGap _ _ Q.pr (sub_pos.mpr h) hd

theorem diff_right (hb : b ∈ Q.B) (h : Q.a < Q.T*b*Q.r) :
    ∃ γ ∈ Q.F, ∃ β ∈ Q.B, Q.T*b*Q.r-Q.a = β / γ := by
  have hr := Q.pr
  have h' : Q.rev.a < Q.rev.T*b := (div_lt_iff₀ hr).mpr h
  obtain ⟨γ,hγ,β,hβ,hq⟩ := Q.rev.diff_left hb h'
  refine ⟨γ,hγ,β,hβ,?_⟩
  have ht := congrArg Inv.inv hq
  rw [inv_div, inv_div] at ht
  rw [←ht]
  change _ = (Q.T*b-Q.a/Q.r)/Q.r⁻¹
  field_simp

theorem lower_left : Q.T-Q.r ≤ Q.a := by
  by_cases h : Q.a < Q.T*1
  · obtain ⟨α,hα,β,hβ,hq⟩ := Q.diff_left Q.mid h
    have hg := (one_le_div (Q.center _ hβ).1).mpr ((Q.center _ hβ).2.trans (Q.lower _ hα))
    rw [←hq,one_le_div (sub_pos.mpr h)] at hg
    linarith
  · linarith [Q.pr]

theorem lower_right : Q.T*Q.r-1 ≤ Q.a := by
  by_cases h : Q.a < Q.T*1*Q.r
  · obtain ⟨γ,hγ,β,hβ,hq⟩ := Q.diff_right Q.mid h
    have hg := (div_le_one (zero_lt_one.trans_le (Q.upper _ hγ))).mpr
      ((Q.center _ hβ).2.trans (Q.upper _ hγ))
    rw [←hq] at hg
    linarith
  · linarith

theorem two_sums : code (Q.x + Q.T • Q.z) ∈ Q.D ∧
    code (Q.T • Q.x + Q.z) ∈ Q.D := by
  simpa only [one_smul] using Q.cross _ Q.left _ Q.right

end SpokeTriple

end Directions.Critical
