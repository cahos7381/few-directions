module

public import Directions.Staircase.Stair28Products

/-!
# No gaps in the cluster set along arithmetic progressions
-/

@[expose] public section
noncomputable section

open Finset Complex Filter
open scoped Topology Classical

namespace Directions
open Arithmetic Literal Wiring.Sectors
namespace Arithmetic.Stair

variable {P V : Finset ℂ} {K : IntermediateField ℚ ℝ} {n m M k t h q d : ℕ}

local notation "κ" => Real.exp (-Real.eulerMascheroniConstant)
variable {α x r a b δ : ℝ} {f : ℕ → ℕ} {F : Class}

variable {Q u : ℕ}

/-- Multiplying by Q+1 preserves the residue modulo Q. All prime factors
of the multiplier are already present after the very first step. -/
theorem grows (hk : 0<k) (hQ : 0<Q) (ht : 0<t) (ha : 0<a) :
    ∃ j : ℕ, a < value (k*((Q+1)^j*t)) ((Q+1)^j*t) := by
  have hp : 0<(Q+1)*t := by positivity
  have hφ := phiRatio_pos hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (loglog_atTop.eventually
    (eventually_gt_atTop (a*(2*k)/phiRatio ((Q+1)*t))))
  let w := (Q+1)^N*t
  have hw : 0<w := by unfold w;positivity
  have hw' : N≤k*w := by
    have ha : N≤(Q+1)^N := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) N)
    exact (ha.trans (Nat.le_mul_of_pos_right _ ht)).trans (Nat.le_mul_of_pos_left _ hk)
  have hz : phiRatio ((Q+1)*t) ≤ phiRatio w := by
    apply phiRatio_support hw hp
    intro p h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primeFactors.mpr ⟨hpr,hpr.dvd_mul.mpr
      ((hpr.dvd_mul.mp hd).imp hpr.dvd_of_dvd_pow id),hp.ne'⟩
  refine ⟨N,?_⟩
  rw [value_multiple hk hw,lt_div_iff₀ (by positivity)]
  have hg := (div_lt_iff₀ hφ).mp (hN _ hw')
  have hh : 0 ≤ loglog (k*w) := by
    by_contra! he
    have hl := mul_neg_of_neg_of_pos he hφ
    exact (not_lt.mpr (by positivity : 0 ≤ a*(2*k))) (hg.trans hl)
  exact hg.trans_le (mul_le_mul_of_nonneg_left hz hh)

/-- Every open interval above the lowest admissible asymptotic value is
visited infinitely often. The movement can jump down freely. -/
theorem hit (hk : 0<k) (hQ : 0<Q) (hs : base k Q u < b) (hab : a<b) :
    ∃ᶠ j : ℕ in atTop, a<value (k*(u+Q*j)) (u+Q*j) ∧
      value (k*(u+Q*j)) (u+Q*j)<b := by
  obtain ⟨c,hc,hbc⟩ := exists_between (max_lt hs hab)
  have h₁ := (le_max_left ..).trans_lt hc
  have h₂ := (le_max_right ..).trans_lt hc
  have hpos := (base_pos hk Q u).trans h₁
  have h2 : (0:ℝ)<2*k := by positivity
  have ht := upward hk (mul_pos hpos h2) (mul_lt_mul_of_pos_right hbc h2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  apply along_frequently (p:=fun t => a<value (k*t) t ∧ value (k*t) t<b) hQ
  apply frequently_atTop.mpr
  intro M
  obtain ⟨t,ht,hb,hc'⟩ := frequently_atTop.mp (low_base hk hQ h₁) (N+M+Q+1)
  have hp : 0<t := by omega
  let f := fun j : ℕ => (Q+1)^j*t
  have hv : ∃ j : ℕ, c<value (k*f j) (f j) := grows hk hQ hp hpos
  generalize he : Nat.find hv = j
  have hx := Nat.find_spec hv
  rw [he] at hx
  rcases j with _|j
  · simp [f] at hx
    exact False.elim (hx.not_ge hc'.le)
  have hlow : value (k*f j) (f j) ≤ c :=
    not_lt.mp (Nat.find_min hv (show j<Nat.find hv by omega))
  have hstep : f (j+1)=(Q+1)*f j := by unfold f;rw [pow_succ];ring
  have hp' : t ≤ f j := Nat.le_mul_of_pos_left _ (by positivity)
  have hQ' : (Q+1) ≡ 1 [MOD Q] := by rw [add_comm];exact Nat.add_mod_right ..
  have hh : (Q+1)^(j+1)≡1 [MOD Q] := by simpa using hQ'.pow (j+1)
  refine ⟨f (j+1),?_,?_,h₂.trans hx,?_⟩
  · exact le_trans (by omega : M≤t) (Nat.le_mul_of_pos_left _ (by positivity))
  · exact (hh.mul_right t).trans (by simpa using hb)
  rw [hstep,value_multiple hk (by positivity),mul_left_comm k,div_lt_iff₀ h2]
  rw [value_multiple hk (by omega),div_le_iff₀ h2] at hlow
  exact hN (f j) (by omega) _ (by omega) (by omega) _ _
    (phiRatio_dvd (by omega) (by positivity) (Nat.dvd_mul_left _ _)) hlow

end Arithmetic.Stair
end Directions
