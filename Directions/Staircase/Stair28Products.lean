module

public import Directions.Staircase.Stair28Step

/-!
# Interpolating the normalized totient within any fixed progression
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

def base (k Q u : ℕ) := κ/(2*(k:ℝ)*phiRatio (excluded Q u))

theorem base_pos (hk : 0<k) (Q u : ℕ) : 0 < base k Q u := by
  have := phiRatio_pos (excluded_pos Q u)
  unfold base
  positivity

theorem along (hk : 0<k) (hQ : 0<Q) (u : ℕ) :
    Tendsto (fun j => k*(u+Q*j)) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun j => (Nat.le_mul_of_pos_left j hQ).trans
    ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hk))) tendsto_id

theorem mulTop (hk : 0<k) : Tendsto (fun j => k*j) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun j => Nat.le_mul_of_pos_left j hk) tendsto_id

theorem multiplied (hk : 0<k) (ht : 2≤t) (ha : k≤t) :
    loglog (k*t) ≤ loglog t + Real.log 2 := by
  have hp : 0<Real.log t := Real.log_pos (by exact_mod_cast ht)
  apply (loglog_mono ((show 2≤t from ht).trans (Nat.le_mul_of_pos_left _ hk))
    (by nlinarith : k*t≤t^2)).trans
  unfold loglog
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne']
  linarith

/-- Multiplication by a bounded factor makes at most a small upward jump
whenever the old normalized value was bounded. -/
theorem upward (hk : 0<k) (h : 0<a) (hab : a<b) :
    ∀ᶠ t : ℕ in atTop, ∀ w : ℕ, 0<w → w≤t → ∀ x y : ℝ,
      y≤x → loglog (k*t)*x ≤ a → loglog (w*(k*t))*y < b := by
  filter_upwards [eventually_ge_atTop 2,
    (mulTop hk).eventually (loglog_atTop.eventually (eventually_gt_atTop 0)),
    (mulTop hk).eventually (loglog_atTop.eventually
       (eventually_gt_atTop (a*Real.log 2/(b-a))))] with t ht hp hg
  intro w hw hs x y hxy hxa
  have hkt := Nat.le_mul_of_pos_left t hk
  have h₁ := multiplied hw (ht.trans hkt) (hs.trans hkt)
  have h₂ := (div_lt_iff₀ (by linarith : 0<b-a)).mp hg
  have hp' := hp.trans_le (loglog_mono (ht.trans hkt)
    (Nat.le_mul_of_pos_left _ hw))
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ h.le,
    mul_le_mul_of_nonneg_left hxa hp'.le,
    mul_le_mul_of_nonneg_left hxy (mul_pos hp hp').le]

theorem lower_base (hk : 0<k) (hQ : 0<Q) (hr : r < base k Q u) :
    ∀ᶠ j : ℕ in atTop, r < value (k*(u+Q*j)) (u+Q*j) := by
  let R := excluded Q u
  have hR := excluded_pos Q u
  have hφ := phiRatio_pos hR
  unfold base at hr
  rw [lt_div_iff₀ (by positivity)] at hr
  obtain ⟨a,ha,hac⟩ := exists_between (max_lt (Real.exp_pos _) hr)
  have ha' := (le_max_left ..).trans_lt ha
  have hr' := (le_max_right ..).trans_lt ha
  filter_upwards [(along hk hQ u).eventually (mertens_input.lower_range ha' hac hR),
    eventually_ge_atTop 1] with j hl hj
  let t := u+Q*j
  have ht : 0<t := by unfold t;positivity
  have hb : t≡u [MOD Q] := Nat.add_mul_mod_self_left ..
  have he := hl (R*t) (Nat.mul_pos hR ht) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk))
  change a ≤ loglog (k*t)*phiRatio (excluded Q u*t) at he
  rw [phiRatio_coprime (excluded_coprime hb)] at he
  rw [value_multiple hk ht,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ hφ.le
  change r*(2*k)*phiRatio (excluded Q u) < loglog (k*t)*phiRatio t*phiRatio (excluded Q u)
  linarith only [he,hr']

theorem low_base (hk : 0<k) (hQ : 0<Q) (hr : base k Q u < r) :
    ∃ᶠ t : ℕ in atTop, t≡u [MOD Q] ∧ value (k*t) t < r := by
  have hφ := phiRatio_pos (excluded_pos Q u)
  unfold base at hr
  rw [div_lt_iff₀ (by positivity)] at hr
  obtain ⟨a,ha,ha'⟩ := exists_between hr
  have hs := upward (by decide : 0<1) ((Real.exp_pos _).trans ha) ha'
  apply ((mertens_input.progression_low (Real.exp_pos _) ha hQ u).and_eventually
    (hs.and (eventually_ge_atTop (k+2)))).mono
  rintro t ⟨⟨ht,he⟩,hu,hl⟩
  have hz := hu k hk (by omega) (phiRatio (excluded Q u)*phiRatio t)
    (phiRatio (excluded Q u)*phiRatio t) le_rfl
  rw [one_mul] at hz
  have h₁ := hz ((mul_le_mul_of_nonneg_right (loglog_mono (by omega : 2≤t) (by omega : t≤2*t))
    (mul_nonneg (phiRatio_nonneg _) (phiRatio_nonneg _))).trans he)
  refine ⟨ht,?_⟩
  rw [value_multiple hk (by omega),div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ hφ.le
  linarith only [h₁]

end Arithmetic.Stair
end Directions
