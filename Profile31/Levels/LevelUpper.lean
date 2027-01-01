/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Levels.LevelTransfer

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

/-! The sharp leading upper coefficients at every sufficiently large size. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}

theorem overhead (T : Finset Point) :
    Tendsto (fun k : ℕ => ((T.card^2:ℕ):ℝ)*log k/k) atTop (nhds 0) := by
  have hh : Tendsto (fun k : ℕ => log k/(k:ℝ)) atTop (nhds 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  simpa only [mul_div_assoc,mul_zero] using hh.const_mul ((T.card^2:ℕ):ℝ)

theorem Two.algebraic_upper (h : Two T p z) (hn : ¬Flat T) (hi : IsAlgebraic ℚ (p.2/z.2))
    {a : ℝ} (ha : dim T p z*log (weightedMass (p.2/z.2)) < a) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ (excess A T:ℝ)*log k/k < a := by
  let ε := (a-dim T p z*log (weightedMass (p.2/z.2)))/2
  have he : 0<ε := by unfold ε;linarith
  filter_upwards [eventually_ge_atTop 1,h.algebraic_raw hn hi he W,
    (overhead T).eventually (gt_mem_nhds he)] with k hk hh hc
  obtain ⟨A,hw,ha',hu⟩ := hh
  have hp : 0<(k:ℝ) := by positivity
  refine ⟨A,hw,ha',?_⟩
  rw [div_lt_iff₀ hp] at hc ⊢
  unfold ε at hc hu
  linarith only [hc,hu]

theorem Two.universal (h : Two T p z) :
    ∃ C : ℝ, 0<C ∧ ∀ W : Finset ℂ, ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ,
      W⊆A ∧ A.card=k ∧ (excess A T:ℝ)*log k ≤ (k:ℝ)*(dim T p z*log (log k)+C) := by
  obtain ⟨v,hv⟩ := generators T p z
  obtain ⟨C,hC,hh⟩ := two_upper_refined h.nonzero v h.multiplier hv
  refine ⟨C+1,by positivity,fun W => ?_⟩
  filter_upwards [eventually_ge_atTop 1,hh (W.image (coord p z)),
    (overhead T).eventually (gt_mem_nhds zero_lt_one)] with k hk hu hc
  obtain ⟨B,hB,hk',hb⟩ := hu
  obtain ⟨A,hw,ha,he⟩ := h.decode hB
  refine ⟨A,hw,ha.trans hk',?_⟩
  have hl : 0≤log k := log_nonneg (by exact_mod_cast hk)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hl).trans
  rw [Nat.cast_add,add_mul,←add_assoc,mul_add _ _ (1:ℝ),mul_one]
  have hc' := (div_lt_iff₀ (by positivity : 0<(k:ℝ))).mp hc
  rw [one_mul] at hc'
  exact add_le_add hb hc'.le

end Levels

end ComplexGap

end Directions.Critical
