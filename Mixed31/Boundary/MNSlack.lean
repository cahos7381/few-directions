/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNZone

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Absorb polynomial multiplicity by an arbitrary fixed slack in
the information rate, with an additive constant uniform in m. -/

open Real

theorem log_slack {ρ σ : ℝ} (hlt : σ<ρ) (c : ℕ) :
    ∃ R : ℝ, 0≤R ∧ ∀ m : ℕ,
      (m:ℝ)*σ+log (2*((m:ℝ)+1)^c) ≤ m*ρ+R := by
  let a := (ρ-σ)/((c:ℝ)+1)
  have ha : 0<a := div_pos (sub_pos.mpr hlt) (by positivity)
  have hh : (c:ℝ)*a ≤ ρ-σ := by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine ⟨log 2+c*(a+|log a|),add_nonneg (log_nonneg (by norm_num)) (by positivity),?_⟩
  intro m
  have hu := log_le_sub_one_of_pos (show 0<a*((m:ℝ)+1) by positivity)
  rw [log_mul ha.ne' (by positivity)] at hu
  have hv : log ((m:ℝ)+1) ≤ a*m+(a+|log a|) := by
    linarith only [hu,neg_le_abs (log a)]
  rw [log_mul (by norm_num) (by positivity),log_pow]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg c)]

theorem loss_point {M n p s t w l R : ℝ} (hM : 0≤M) (hn : 0<n) (hp : 0<p)
    (hs : 0<s) (hst : s≤t) (htw : t≤w) (hl : 0≤l) (hR : 0≤R)
    (hm : M+log (2*p)≤log n+R) (hpack : n*s≤p*w+l) :
    max (M-(log t-log s)) 0 ≤ R+(log w-log t)+(2*M/n)*(l/s) := by
  have ht := hs.trans_le hst
  have hw := ht.trans_le htw
  have hw' := sub_nonneg.mpr (log_le_log ht htw)
  have hcost : 0≤(2*M/n)*(l/s) := by positivity
  apply max_le _ (by positivity)
  by_cases hh : 2*l≤n*s
  · have hq : n*s≤2*p*w := by linarith only [hh,hpack]
    have hv := log_le_log (mul_pos hn hs) hq
    rw [log_mul hn.ne' hs.ne',log_mul (by positivity) hw.ne'] at hv
    linarith only [hm,hv,hcost]
  have hq : M ≤ (2*M/n)*(l/s) := by
    rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hh) hM]
  linarith only [hR,hw',hq,log_le_log hs hst]

end Directions.Critical.ComplexGap.Mixed.Neigh
