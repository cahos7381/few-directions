/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripBasis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

/-! Sharp upper bounds for a finite interval of height classes. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}
variable {V : Finset ℂ}

theorem ChartData.algebraic_raw (h : ChartData T p z V) (hi : IsAlgebraic ℚ (p.2/z.2))
    {ε : ℝ} (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      (excess A T:ℝ)*log k ≤
        (k:ℝ)*(rank T p z V*log (weightedMass (p.2/z.2))+ε)+(T.card^2:ℕ)*log k := by
  obtain ⟨v,hv⟩ := cover T p z V
  have hh := cyclic_upper_mahler h.nonzero v ⟨_,h.contains⟩ h.unit h.move hv
    (Height.primitive_nonzero _) (Height.primitive_root hi) he (W.image (coord p z))
  filter_upwards [eventually_ge_atTop 1,hh] with k hk hu
  obtain ⟨B,hB,hk',hb⟩ := hu
  obtain ⟨A,hw,ha,he⟩ := h.decode hB
  rw [measure_identity] at hb
  refine ⟨A,hw,ha.trans hk',?_⟩
  have hl : 0≤log k := log_nonneg (by exact_mod_cast hk)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hl).trans
  rw [Nat.cast_add,add_mul]
  exact add_le_add_left hb _

theorem ChartData.algebraic_upper (h : ChartData T p z V) (hi : IsAlgebraic ℚ (p.2/z.2))
    {a : ℝ} (ha : rank T p z V*log (weightedMass (p.2/z.2)) < a) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ (excess A T:ℝ)*log k/k < a := by
  let ε := (a-rank T p z V*log (weightedMass (p.2/z.2)))/2
  have he : 0<ε := by unfold ε;linarith
  filter_upwards [eventually_ge_atTop 1,h.algebraic_raw hi he W,
    (overhead T).eventually (gt_mem_nhds he)] with k hk hh hc
  obtain ⟨A,hw,ha',hu⟩ := hh
  have hp : 0<(k:ℝ) := by positivity
  refine ⟨A,hw,ha',?_⟩
  rw [div_lt_iff₀ hp] at hc ⊢
  unfold ε at hc hu
  linarith only [hc,hu]

theorem ChartData.universal (h : ChartData T p z V) :
    ∃ C : ℝ, 0<C ∧ ∀ W : Finset ℂ, ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ,
      W⊆A ∧ A.card=k ∧ (excess A T:ℝ)*log k ≤ (k:ℝ)*(rank T p z V*log (log k)+C) := by
  obtain ⟨v,hv⟩ := cover T p z V
  obtain ⟨C,hC,hh⟩ := cyclic_upper_refined h.nonzero v ⟨_,h.contains⟩ h.unit h.move hv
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

end Strip

end Levels

end ComplexGap

end Directions.Critical
