/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreInvert
public import Profile31.Fill.CGFillEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! Extremal cost at every prescribed size. One may additionally
require the two points of a marked unit interval to be present. -/

open Real

def eligible (mark : Bool) (k : ℕ) (A : Finset ℂ) :=
  A.card=k ∧ (mark=true → 0∈A ∧ 1∈A)

def leastExcess (T : Finset Point) (k : ℕ) (mark : Bool) :=
  sInf {e : ℕ | ∃ A : Finset ℂ, eligible mark k A ∧ excess A T=e}

theorem minimum_attained (T : Finset Point) {k : ℕ} (hk : 2≤k) (mark : Bool) :
    ∃ A : Finset ℂ, eligible mark k A ∧ excess A T = leastExcess T k mark := by
  let B := (range k).image (Nat.cast : ℕ → ℂ)
  have hb : eligible mark k B := by
    refine ⟨by rw [show B=(range k).image (Nat.cast : ℕ → ℂ) from rfl,
      card_image_of_injective _ Nat.cast_injective,card_range],fun _ => ?_⟩
    exact ⟨mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩,
      mem_image.mpr ⟨1,mem_range.mpr hk,by simp⟩⟩
  exact Nat.sInf_mem (s:={e : ℕ | ∃ A : Finset ℂ, eligible mark k A ∧ excess A T=e})
    ⟨_,B,hb,rfl⟩

theorem minimum_le {A : Finset ℂ} {k : ℕ} (h : A.card=k) (h₀ : 0∈A) (h₁ : 1∈A)
    (T : Finset Point) (mark : Bool) : leastExcess T k mark ≤ excess A T :=
  Nat.sInf_le (s:={e : ℕ | ∃ A : Finset ℂ, eligible mark k A ∧ excess A T=e})
    ⟨A,⟨h,fun _ => ⟨h₀,h₁⟩⟩,rfl⟩

theorem loglog_top : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

def relative (T : Finset Point) (k : ℕ) (mark : Bool) : ℝ :=
  (leastExcess T k mark:ℝ) * log k / ((k:ℝ) * log (log k))

theorem uniform_interval :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℂ, 1<‖q‖ → Transcendental ℚ q → ∀ mark : Bool,
      1 - (log (log (log k))+2)/log (log k) ≤ relative (triangle q) k mark ∧
      relative (triangle q) k mark ≤ 1 + 2/log (log k) := by
  filter_upwards [eventually_ge_atTop 2,loglog_top.eventually (eventually_ge_atTop 1),
    triangle_upper_sharp (by norm_num : (0:ℝ)<1)] with k hk hl hu q hq ht mark
  have hp : 0<log (log k) := zero_lt_one.trans_le hl
  have hk' : 0<(k:ℝ) := by positivity
  have hn : 0<log k := log_pos (by exact_mod_cast (show 1<k by omega))
  unfold relative
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · obtain ⟨A,⟨ha,_⟩,he⟩ := minimum_attained (triangle q) hk mark
    have hv := explicit_lower (A:=A) (by omega) (by rw [ha];exact hl) hq ht
    rw [ha,he] at hv
    convert hv using 1
    field_simp
    ring
  obtain ⟨A,h₀,h₁,ha,hb⟩ := hu q hq
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (minimum_le ha h₀ h₁ _ _)) hn.le).trans
    (hb.trans_eq ?_)
  field_simp
  ring

end Fibres

end ComplexGap

end Directions.Critical
