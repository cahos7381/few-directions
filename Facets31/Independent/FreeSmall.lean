/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeScales

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

open GrowthTypes
variable {b : Bool} {s : ℕ} {C : ℝ} {u : ℕ → ℕ}

theorem value_decay (d : ℕ) (u : ℕ → ℕ)
    (h : ∀ a : ℝ, 0<a → ∀ᶠ k : ℕ in atTop, value d k (u k)<a) :
    Tendsto (fun k : ℕ => value d k (u k)) atTop (nhds (cost d 0)) := by
  rw [show cost d 0=0 by simp [cost],tendsto_order]
  refine ⟨fun a ha => ?_,h⟩
  filter_upwards [value_nonneg d u] with k hk
  exact ha.trans_le hk

theorem strict_decay (hl : Law T s b) (hs : s<d) : limitAt T d 0 := by
  obtain ⟨C,hC,hu⟩ := majorant hl
  intro mark
  let u := fun k => leastExcess T k (mark k)
  have he : ∀ᶠ k : ℕ in atTop, ((u k:ℝ)/k)^s * W k ≤ C*factor b k :=
    hu.mono fun k hk => hk _
  apply value_decay d u
  intro a ha
  filter_upwards [Strip.scale,iterate_le b,he,tiny hC he zero_lt_one,
    tiny hC he (by positivity : 0<a/(4*C))] with k hh hf hw h₁ h₂
  obtain ⟨_,hl,hℓ,hL,_⟩ := hh
  have hp := zero_lt_one.trans_le hl
  have hq := zero_lt_one.trans_le hℓ
  have ht := ((mul_le_mul_of_nonneg_left hL (show 0≤((u k:ℝ)/k)^s by positivity)).trans
    hw).trans (mul_le_mul_of_nonneg_left hf hC.le)
  have h₃ := pow_le_pow_of_le_one (show 0≤(u k:ℝ)/k by positivity) h₁.le hs
  rw [pow_succ] at h₃
  rw [value,div_lt_iff₀ hq]
  refine (mul_le_mul_of_nonneg_right h₃ hp.le).trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at h₂
  linarith only [mul_le_mul_of_nonneg_right ht (show 0≤(u k:ℝ)/k by positivity),
    mul_lt_mul_of_pos_right h₂ hq]

theorem uncorrected (hl : Law T d false) : limitAt T d 0 := by
  obtain ⟨C,hC,hu⟩ := majorant hl
  intro mark
  apply value_decay
  intro a ha
  filter_upwards [Strip.scale,hu,loglog_top.eventually (eventually_gt_atTop (C/a))]
    with k hh hw h
  have hv := hw (mark k)
  rw [show factor false k=1 by rfl,mul_one] at hv
  have hp := zero_lt_one.trans_le hh.2.2.1
  rw [value,div_lt_iff₀ hp,mul_comm a]
  exact ((mul_le_mul_of_nonneg_left hh.2.2.2.1 (by positivity)).trans hv).trans_lt
    ((div_lt_iff₀ ha).mp h)


end Free

end Levels

end ComplexGap

end Directions.Critical
