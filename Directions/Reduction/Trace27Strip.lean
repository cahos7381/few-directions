module

public import Directions.Reduction.Trace27Density

/-!
# Transverse strips and a plane rectangle screening hypothesis
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ μ : Measure ℝ} {s b h L D K : ℝ}

def intercept (s : ℝ) (p : ℝ × ℝ) := p.2 - s*p.1

def band (s b h : ℝ) (X : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ X ∧ intercept s p ∈ Ioc (b-h) (b+h)}

def projected (ρ : Measure (ℝ × ℝ)) (s : ℝ) (X : Set ℝ) :=
  (ρ.restrict (Prod.fst ⁻¹' X)).map (intercept s)

instance finite_projected [IsFiniteMeasure ρ] (s : ℝ) (X : Set ℝ) :
    IsFiniteMeasure (projected ρ s X) := by unfold projected; infer_instance

theorem intercept_measurable (s : ℝ) : Measurable (intercept s) := by
  unfold intercept
  fun_prop

theorem band_measurable {X : Set ℝ} (hx : MeasurableSet X) :
    MeasurableSet (band s b h X) :=
  (measurable_fst hx).inter (intercept_measurable _ measurableSet_Ioc)

theorem projected_apply (ρ : Measure (ℝ × ℝ)) (s b h : ℝ) (X : Set ℝ) :
    (projected ρ s X).real (Ioc (b-h) (b+h)) = ρ.real (band s b h X) := by
  unfold projected Measure.real
  rw [Measure.map_apply (intercept_measurable _) measurableSet_Ioc,
    Measure.restrict_apply (intercept_measurable _ measurableSet_Ioc), inter_comm]
  rfl

def bandMass (ρ : Measure (ℝ × ℝ)) (s b : ℝ) (X : Set ℝ) (h : ℝ) :=
  ρ.real (band s b h X) / (2*h)

theorem bandMass_limit [IsFiniteMeasure ρ] {X : Set ℝ} {m : ℝ}
    (hd : DensityAt (projected ρ s X) b m) :
    Tendsto (bandMass ρ s b X) (𝓝[>] 0) (𝓝 m) := by
  have h₁ := density_center hd (show 0 < (1 : ℝ) by norm_num)
  rw [one_mul] at h₁
  unfold densityWindow at h₁
  unfold bandMass
  simpa only [one_mul, projected_apply] using h₁

/-- Only countably many horizontal masks are required for differentiation. -/
def Horizon (X : Set ℝ) : Prop :=
  X = univ ∨ (∃ a b : ℚ, X = Ioc (a : ℝ) b) ∨
    (∃ a : ℚ, X = Iic (a : ℝ)) ∨ ∃ a : ℚ, X = Ioi (a : ℝ)

theorem Horizon.meas {X : Set ℝ} (h : Horizon X) : MeasurableSet X := by
  rcases h with rfl|⟨_, _, rfl⟩|⟨_, rfl⟩|⟨_, rfl⟩
  · exact MeasurableSet.univ
  · exact measurableSet_Ioc
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

def OrdinarySlice (ρ : Measure (ℝ × ℝ)) (s b : ℝ) (μ : Measure ℝ) : Prop :=
  ∀ X : Set ℝ, Horizon X → DensityAt (projected ρ s X) b (μ.real X)

def gapAcross (δ : ℝ) (X Y : Set ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, δ ≤ |x-y|

def stripDirections (s w : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {z | |intercept s z.1 - intercept s z.2| ≤ w * |z.1.1 - z.2.1|}

theorem stripDirections_measurable (s w : ℝ) : MeasurableSet (stripDirections s w) := by
  unfold stripDirections intercept
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-- The label interval is deliberately wider than the angular window. This
absorbs endpoint atoms when transferring a closed-interval estimate. -/
def ScreenFor (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) (D : ℝ) (q : ℕ) (B : ℝ) : Prop :=
    ∀ (s b h w : ℝ) (X Y : Set ℝ), 0 < h → 0 < w → Horizon X → Horizon Y → Apart X Y →
      band s b h X ×ˢ band s b h Y ⊆ stripDirections s w →
      Λ.real (Ioc (s-2*w) (s+2*w)) ≤ D * (ρ.real (band s b h X) + ρ.real (band s b h Y)) →
      ρ.real (band s b h X) * ρ.real (band s b h Y) ≤
        (ρ.real (band s b h X) + ρ.real (band s b h Y))^2 / q +
        B * (ρ.prod ρ).real ((band s b h X ×ˢ band s b h X) ∩ stripDirections s w)

def PlaneScreen (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ q : ℕ, 0 < q → ∃ B : ℝ, 0 ≤ B ∧ ScreenFor ρ Λ D q B

theorem in_band {X : Set ℝ} {p : ℝ × ℝ} (hp : p ∈ band s b h X) :
    |intercept s p - b| ≤ h := by
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hp.2.1, hp.2.2]

theorem cross_band {X Y : Set ℝ}
    (hh : 0 < h) (hk : 0 < K) (hd : gapAcross (2/K) X Y) :
    band s b h X ×ˢ band s b h Y ⊆ stripDirections s (K*h) := by
  rintro ⟨p,q⟩ ⟨hp,hq⟩
  change |intercept s p - intercept s q| ≤ K*h*|p.1-q.1|
  have hlo := (div_le_iff₀ hk).mp (hd _ hp.1 _ hq.1)
  have hi := mul_le_mul_of_nonneg_right hlo hh.le
  have hu := (abs_sub_le (intercept s p) b (intercept s q)).trans
    (add_le_add (in_band hp) ((abs_sub_comm _ _).trans_le (in_band hq)))
  linarith

theorem internal_band {X : Set ℝ} {p q : ℝ × ℝ}
    (hh : 0 < h) (hk : 0 < K) (hd : 0 < D)
    (hdia : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ D)
    (hp : p ∈ band s b h X) (hq : q ∈ band s b h X)
    (hpq : (p,q) ∈ stripDirections s (K*h)) :
    q ∈ band s (intercept s p) ((2*K*D)*h) univ := by
  have h₀ : |intercept s p - intercept s q| ≤ K*h*D :=
    le_trans hpq (mul_le_mul_of_nonneg_left (hdia _ hp.1 _ hq.1) (by positivity))
  have h₁ := abs_sub_le_iff.mp h₀
  have h₂ : 0 < K*h*D := by positivity
  exact ⟨mem_univ _, by linarith only [h₁.1,h₂], by linarith only [h₁.2,h₂]⟩

end Trace
end Directions
