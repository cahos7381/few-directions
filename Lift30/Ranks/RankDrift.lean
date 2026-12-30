/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankStationary

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Reversing two different drifts forces a centered root
-/

@[expose] public section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

def Drift (ρ : ℤ → ℤ) (s : ℝ) : Prop :=
  Tendsto (fun j => (ρ j:ℝ)/(j:ℝ)) cofinite (𝓝 s)

variable {ρ π : ℤ → ℤ} {s t : ℝ} {a b : ℕ → ℕ}

theorem Drift.sub (hs : Drift ρ s) (ht : Drift π t) :
    Drift (fun j => ρ j - π j) (s-t) := by
  unfold Drift at *
  simpa only [Int.cast_sub,sub_div] using hs.sub ht

theorem fraction_eq {x y : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hxy : x = -y) (hne : x / (-(a:ℝ)) + y / (b:ℝ) ≠ 0) :
    (y / (b:ℝ)) / (x / (-(a:ℝ)) + y / (b:ℝ)) = (a:ℝ)/((a:ℝ)+b) := by
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hl : (a:ℝ)+b ≠ 0 := by exact_mod_cast (Nat.add_pos_left ha b).ne'
  apply (div_eq_div_iff hne hl).mpr
  rw [hxy]
  field_simp
  ring

theorem Drift.center_limit (h : Drift ρ s) (hs : s ≠ 0)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hr : ∀ᶠ H in atTop, ρ (-(a H:ℤ)) = -ρ (b H)) :
    Tendsto (fun H => (a H:ℝ) / ((a H:ℝ)+b H)) atTop (𝓝 (1/2:ℝ)) := by
  have h₁ : Tendsto (fun H => -(a H:ℤ)) atTop cofinite :=
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp ha)).mono_right
      atBot_le_cofinite
  have h₂ : Tendsto (fun H => (b H:ℤ)) atTop cofinite :=
    (tendsto_natCast_atTop_atTop.comp hb).mono_right atTop_le_cofinite
  unfold Drift at h
  have hu := h.comp h₁
  have hv := h.comp h₂
  have hn : s+s ≠ 0 := by intro he; apply hs; linarith
  have he : s/(s+s) = 1/2 := by rw [div_eq_div_iff hn (by norm_num)]; ring
  rw [← he]
  apply (hv.div (hu.add hv) hn).congr'
  filter_upwards [hr,ha.eventually (eventually_gt_atTop 0),hb.eventually (eventually_gt_atTop 0),
    (hu.add hv).eventually_ne hn] with H hH ha' hb' hn'
  simp only [Function.comp_apply,Int.cast_neg,Int.cast_natCast] at hn' ⊢
  exact fraction_eq ha' hb' (by exact_mod_cast hH) hn'

theorem Drift.center (h : Drift ρ s) (hs : s ≠ 0)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hr : ∀ᶠ H in atTop, ρ (-(a H:ℤ)) = -ρ (b H)) :
    ∀ᶠ H in atTop, Center (a H) (b H) := by
  have ht := h.center_limit hs ha hb hr
  filter_upwards [ht.eventually (Ioo_mem_nhds (show (2:ℝ)/5 < 1/2 by norm_num)
    (show (1:ℝ)/2 < 3/5 by norm_num)),ha.eventually (eventually_ge_atTop 10)] with H hH hn
  have hl : 0 < (a H:ℝ) + b H := by exact_mod_cast show 0 < a H + b H by omega
  have h₁ := (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 5) hl).mp hH.1
  have h₂ := (div_lt_div_iff₀ hl (by norm_num : (0:ℝ) < 5)).mp hH.2
  rw [mul_comm (a H:ℝ) 5] at h₁ h₂
  exact ⟨by omega,by exact_mod_cast h₁.le,by exact_mod_cast h₂.le⟩

def Reverses (a b : ℕ → ℕ) : Prop :=
  Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
    ∃ (ρ π : ℤ → ℤ) (s t : ℝ), Drift ρ s ∧ Drift π t ∧ s ≠ t ∧
      ∀ᶠ H in atTop, ρ (-(a H:ℤ)) - π (-(a H:ℤ)) = -(ρ (b H) - π (b H))

theorem Reverses.center (h : Reverses a b) : ∀ᶠ H in atTop, Center (a H) (b H) := by
  obtain ⟨ha,hb,ρ,π,s,t,hs,ht,hne,hr⟩ := h
  exact (hs.sub ht).center (sub_ne_zero.mpr hne) ha hb hr

theorem no_reversals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → Ω} {U : Set Ω} {a b : ℕ → Ω → ℕ}
    (ht : MeasurePreserving T μ μ) (hU : MeasurableSet U)
    (ha : ∀ H, Measurable (a H)) (hb : ∀ H, Measurable (b H))
    (hm : ∀ H, Moves μ T U (a H) (b H))
    (hr : ∀ᵐ ω ∂μ, ω ∈ U → Reverses (fun H => a H ω) (fun H => b H ω)) :
    μ U = 0 := by
  apply stationary_not_centered ht hU ha hb hm
  filter_upwards [hr] with ω hw hu
  exact (hw hu).center

end Directions.BandGap.Lift.Rank
