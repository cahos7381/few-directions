module

public import Directions.Reduction.Trace27Area

/-!
# Joint transverse law with horizontal and vertical pairs grouped separately
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {s b h R T : ℝ}

def joined (P : Measure (ℝ × ℝ)) := (P.prod P).map split

def target (γ : Measure ℝ) (T : ℝ) := (γ.prod γ).prod ((slabTime T).prod (slabTime T))

instance joined_finite (P : Measure (ℝ × ℝ)) [IsFiniteMeasure P] :
    IsFiniteMeasure (joined P) := by unfold joined; infer_instance

instance target_finite [IsFiniteMeasure γ] (T : ℝ) : IsFiniteMeasure (target γ T) := by
  unfold target
  infer_instance

theorem split_rectangle (P : Measure (ℝ × ℝ)) [IsFiniteMeasure P]
    {X Y A D : Set ℝ} (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (ha : MeasurableSet A) (hd : MeasurableSet D) :
    (joined P).real ((X ×ˢ Y) ×ˢ (A ×ˢ D)) =
      P.real (X ×ˢ A) * P.real (Y ×ˢ D) := by
  have he : split ⁻¹' ((X ×ˢ Y) ×ˢ (A ×ˢ D)) = (X ×ˢ A) ×ˢ (Y ×ˢ D) := by
    ext z
    change ((z.1.1 ∈ X ∧ z.2.1 ∈ Y) ∧ (z.1.2 ∈ A ∧ z.2.2 ∈ D)) ↔
      ((z.1.1 ∈ X ∧ z.1.2 ∈ A) ∧ (z.2.1 ∈ Y ∧ z.2.2 ∈ D))
    tauto
  rw [← measureReal_prod_prod]
  unfold joined Measure.real
  rw [Measure.map_apply measurable_split ((hx.prod hy).prod (ha.prod hd)),he]

theorem joined_limit [IsFiniteMeasure ρ] [IsFiniteMeasure γ] (hs : OrdinarySlice ρ s b γ)
    (T : ℝ) :
    MaskLimit (planeMasks.prod planeMasks) (fun h => joined (zoom ρ s b T h))
      (𝓝[>] 0) (target γ T) := by
  rintro _ ⟨_,⟨X,hx,Y,hy,rfl⟩,_,⟨A,ha,D,hd,rfl⟩,rfl⟩
  have ht₁ := hs.zoom_limit T (X ×ˢ A) ⟨X,hx,A,ha,rfl⟩
  have ht₂ := hs.zoom_limit T (Y ×ˢ D) ⟨Y,hy,D,hd,rfl⟩
  change Tendsto (fun h => (joined (zoom ρ s b T h)).real ((X ×ˢ Y) ×ˢ (A ×ˢ D))) _
    (𝓝 ((target γ T).real ((X ×ˢ Y) ×ˢ (A ×ˢ D))))
  simp_rw [split_rectangle _ (Horizon.meas hx) (Horizon.meas hy) (Horizon.meas ha)
    (Horizon.meas hd)]
  have hu := ht₁.mul ht₂
  rw [target,measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod]
  rw [flat,measureReal_prod_prod,measureReal_prod_prod] at hu
  convert hu using 2
  ring

theorem target_null_horizontal [IsFiniteMeasure γ] (T : ℝ) {U : Set (ℝ × ℝ)}
    (hu : (γ.prod γ) U = 0) :
    target γ T (Prod.fst ⁻¹' U) = 0 := by
  have he : (Prod.fst : Pair → ℝ × ℝ) ⁻¹' U = U ×ˢ univ := by
    ext z
    exact ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
  rw [target,he,Measure.prod_prod,hu,zero_mul]

theorem product_len_null [IsFiniteMeasure γ] [NullSingletonClass γ] (d : ℝ) :
    (γ.prod γ) {x | len x = d} = 0 := by
  have hm : MeasurableSet {x | len x = d} := by
    unfold len
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  have hn (a : ℝ) : γ (Prod.mk a ⁻¹' {x | len x = d}) = 0 := by
    apply measure_mono_null _ (measure_union_null
      (measure_singleton (a+d)) (measure_singleton (a-d)))
    intro t ht
    change |t-a| = d at ht
    rcases le_total 0 (t-a) with hp|hp
    · rw [abs_of_nonneg hp] at ht
      exact Or.inl (show t = a+d by linarith)
    · rw [abs_of_nonpos hp] at ht
      exact Or.inr (show t = a-d by linarith)
  rw [Measure.prod_apply hm]
  simp only [hn,lintegral_zero]

theorem product_distinct [IsFiniteMeasure γ] [NullSingletonClass γ] :
    ∀ᵐ x ∂γ.prod γ, x.2 ≠ x.1 := by
  rw [ae_iff]
  apply measure_mono_null _ (product_len_null 0)
  intro x hx
  change ¬ x.2 ≠ x.1 at hx
  change |x.2 - x.1| = 0
  rw [not_not.mp hx,sub_self,abs_zero]

end Chord

end Trace
end Directions
