module

public import Directions.Reduction.Trace27Internal

/-!
# The plane rectangle inequality passes to every ordinary slice
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {μ Λ : Measure ℝ}
variable {s b h D K m l C B : ℝ} {X Y : Set ℝ} {q : ℕ}

theorem separated_disjoint (hk : 0 < K) (hg : gapAcross (2/K) X Y) : Disjoint X Y := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hp : 0 < (2:ℝ)/K := by positivity
  simpa using hp.trans_le (hg _ hx _ hy)

def labelFactor (K C m : ℝ) := 2 * (2*K*|C| + 1) / m

theorem labelFactor_pos (hk : 0 < K) (hm : 0 < m) (C : ℝ) :
    0 < labelFactor K C m := by unfold labelFactor; positivity

theorem label_budget [IsFiniteMeasure Λ] (hl : DensityAt Λ s l)
    (hc : l ≤ C) (hk : 0 < K) (hm : 0 < m)
    (hy : ∀ᶠ h : ℝ in 𝓝[>] 0, m/2 ≤ bandMass ρ s b Y h) (X : Set ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Λ.real (Ioc (s-2*(K*h)) (s+2*(K*h))) ≤
      labelFactor K C m * (ρ.real (band s b h X) + ρ.real (band s b h Y)) := by
  have hlt : 2*K*l < 2*K*|C| + 1 := by
    linarith only [mul_le_mul_of_nonneg_left (hc.trans (le_abs_self _))
      (show 0 ≤ 2*K by positivity)]
  filter_upwards [(density_center hl (show 0 < 2*K by positivity)).eventually
    (eventually_lt_nhds hlt), hy, eventually_mem_nhdsWithin] with h ht hu hp
  change 0 < h at hp
  change densityWindow Λ s (2*K) h < _ at ht
  rw [← div_le_div_iff_of_pos_right (show 0 < 2*h by positivity),
    mul_div_assoc, ← mul_assoc 2 K h]
  refine (le_of_lt ht).trans ?_
  calc
    _ = labelFactor K C m * (m/2) := by unfold labelFactor; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (labelFactor_pos hk hm C).le
      rw [add_div]
      exact hu.trans (le_add_of_nonneg_left (div_nonneg measureReal_nonneg (by positivity)))

theorem scale_screen {x y z t u : ℝ} (ht : 0 < t) (hb : 0 ≤ B)
    (hz : z ≤ x*(u*t)) (hs : x*y ≤ (x+y)^2/q + B*z) :
    x/t * (y/t) ≤ (x/t + y/t)^2/q + B * (x/t) * u := by
  have hm := mul_le_mul_of_nonneg_left hz hb
  rw [← mul_div_mul_comm, ← add_div, div_pow, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (x+y)^2/q + B * (x*(u*t)) := hs.trans (add_le_add le_rfl hm)
    _ = _ := by field_simp

theorem screen_to_slice [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsFiniteMeasure μ]
    (hs : ScreenFor ρ Λ (labelFactor K C m) q B) (hb : 0 ≤ B)
    (ho : OrdinarySlice ρ s b μ) (hl : DensityAt Λ s l) (hc : l ≤ C)
    (hk : 0 < K) (hm : 0 < m) (hd : 0 < D)
    (hx : Horizon X) (hy : Horizon Y) (hg : gapAcross (2/K) X Y)
    (hdia : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ D) (hmY : m ≤ μ.real Y) :
    μ.real X * m ≤ mass μ ^ 2 / q + B * (4*K*D) * mass μ ^ 2 := by
  have hm' : 0 < mass μ := (hm.trans_le hmY).trans_le (measureReal_mono (subset_univ _))
  have htx := bandMass_limit (ho X hx)
  have hty := bandMass_limit (ho Y hy)
  have hn : ∀ᶠ h : ℝ in 𝓝[>] 0, m/2 ≤ bandMass ρ s b Y h :=
    hty.eventually (eventually_ge_nhds (by linarith))
  have hpair : μ.real X * μ.real Y ≤ (μ.real X + μ.real Y)^2 / q +
      B * μ.real X * (4*K*D*mass μ) := by
    apply le_of_tendsto_of_tendsto (htx.mul hty)
      ((((htx.add hty).pow 2).div_const (q:ℝ)).add
        ((htx.const_mul B).mul_const (4*K*D*mass μ)))
    filter_upwards [ordinary_internal ho hm' hx hk hd hdia, label_budget hl hc hk hm hn X,
      eventually_mem_nhdsWithin] with h hu hv hp
    change 0 < h at hp
    exact scale_screen (by positivity) hb hu
      (hs s b h (K*h) X Y hp (by positivity) hx hy ⟨2/K,by positivity,hg⟩
        (cross_band hp hk hg) hv)
  have hu : μ.real X + μ.real Y ≤ mass μ := by
    rw [← measureReal_union (separated_disjoint hk hg) hy.meas]
    exact measureReal_mono (subset_univ _)
  have hx' : μ.real X ≤ mass μ := measureReal_mono (subset_univ _)
  refine (mul_le_mul_of_nonneg_left hmY measureReal_nonneg).trans (hpair.trans ?_)
  apply add_le_add
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg measureReal_nonneg measureReal_nonneg) hu 2)
      (by positivity)
  · calc
      _ ≤ B * mass μ * (4*K*D*mass μ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx' hb) (by positivity)
      _ = _ := by ring

end Trace
end Directions
