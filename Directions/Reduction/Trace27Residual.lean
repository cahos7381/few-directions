module

public import Directions.Reduction.Trace27Moving

/-!
# Quantitative exclusion of residual mass above the central point
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ}
variable {s b D K l m B ε : ℝ} {X Y : Set ℝ} {q : ℕ}

def Anchored (ρ : Measure (ℝ × ℝ)) (s b : ℝ) : Prop :=
  ∃ (Y : Set ℝ) (K w m : ℝ), Horizon Y ∧ 0 < K ∧ 0 < w ∧ 0 < m ∧
    gapAcross (2/K) (Ioc (-w) w) Y ∧
    Tendsto (bandMass ρ s b Y) (𝓝[>] 0) (𝓝 m)

def ThinCore (ρ : Measure (ℝ × ℝ)) (s b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℚ, 0 < (t : ℝ) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, bandMass ρ s b (Ioc (-(t:ℝ)) t) h ≤ ε

theorem bandMass_nn (ρ : Measure (ℝ × ℝ)) (s b : ℝ) (X : Set ℝ) {h : ℝ}
    (hh : 0 < h) : 0 ≤ bandMass ρ s b X h :=
  div_nonneg measureReal_nonneg (by positivity)

theorem core_estimate [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (ho : ObservationBound ρ Λ)
    (hs : ScreenFor ρ Λ (labelFactor K l m) q B) (hb : 0 ≤ B)
    (hl : DensityAt Λ s l) (hk : 0 < K) (hd : 0 < D) (hm : 0 < m)
    (hx : Horizon X) (hy : Horizon Y) (hg : gapAcross (2/K) X Y)
    (hdia : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ D)
    (ht : Tendsto (bandMass ρ s b Y) (𝓝[>] 0) (𝓝 m)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      bandMass ρ s b X h * (m/2) ≤ (farBound K l + 2*m)^2/q +
        B * farBound K l * (innerBound K l * D) := by
  have hn := ht.eventually (eventually_gt_nhds hm)
  have hu := ht.eventually (eventually_ge_nhds (show m/2 < m by linarith))
  have hv := ht.eventually (eventually_le_nhds (show m < 2*m by linarith))
  filter_upwards [far_mass ho hl hk hg hn, far_internal ho hl hk hd hx hg hdia hn,
    label_budget hl le_rfl hk hm hu X, hu, hv, eventually_mem_nhdsWithin]
    with h hupper hint hbudget hmin hmax hh
  change 0 < h at hh
  have ht' := scale_screen (by positivity) hb hint
    (hs s b h (K*h) X Y hh (by positivity) hx hy ⟨2/K,by positivity,hg⟩
      (cross_band hh hk hg) hbudget)
  have hxn := bandMass_nn ρ s b X hh
  have hyn := bandMass_nn ρ s b Y hh
  refine (mul_le_mul_of_nonneg_left hmin hxn).trans (ht'.trans ?_)
  apply add_le_add
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg hxn hyn) (add_le_add hupper hmax) 2) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper hb)
      (mul_pos (innerBound_pos hk l) hd).le

theorem rational_small {w c : ℝ} (hw : 0 < w) (he : 0 < ε) (hc : 0 ≤ c) :
    ∃ t : ℚ, 0 < (t:ℝ) ∧ (t:ℝ) < w ∧ c*t ≤ ε := by
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (lt_min hw (show 0 < ε/(c+1) by positivity))
  refine ⟨t,ht,(lt_min_iff.mp ht').1,?_⟩
  have hu := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp ht').2
  linarith

theorem anchored_thin [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (ho : ObservationBound ρ Λ) (hs : PlaneScreen ρ Λ)
    (hl : DensityAt Λ s l) (ha : Anchored ρ s b) : ThinCore ρ s b := by
  obtain ⟨Y,K,w,m,hy,hk,hw,hm,hg,ht⟩ := ha
  intro ε he
  let U := (farBound K l + 2*m)^2
  have hu : 0 ≤ U := sq_nonneg _
  have hp : 0 < ε*m/4 := by positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (U / (ε*m/4))
  have hq' : 0 < (q:ℝ) := (div_nonneg hu hp.le).trans_lt hq
  have h₁ : U/q < ε*m/4 := (div_lt_iff₀ hq').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hp).mp hq)
  obtain ⟨B,hb,hb'⟩ := hs _ (labelFactor_pos hk hm l) q (by exact_mod_cast hq')
  have hf := farBound_pos hk l
  have hi := innerBound_pos hk l
  obtain ⟨t,ht₀,htw,h₂⟩ := rational_small hw hp
    (show 0 ≤ 2*B*farBound K l*innerBound K l by positivity)
  refine ⟨t,ht₀,?_⟩
  let X := Ioc (-(t:ℝ)) t
  have hx : Horizon X := Or.inr (Or.inl ⟨-t,t,by simp [X]⟩)
  have hsub : X ⊆ Ioc (-w) w := Ioc_subset_Ioc (neg_le_neg htw.le) htw.le
  have hgap : gapAcross (2/K) X Y := fun x hx => hg x (hsub hx)
  have hj : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ 2*t := by
    intro x h₃ y h₄
    rw [abs_sub_le_iff]
    constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2]
  filter_upwards [core_estimate ho hb' hb hl hk (by positivity) hm hx hy hgap hj ht]
    with h hh
  apply le_of_mul_le_mul_right _ (show 0 < m/2 by positivity)
  apply hh.trans
  unfold U at h₁
  linarith only [h₁,h₂]

end Trace
end Directions
