module

public import Directions.Rotation.Kinetic27Moving

/-!
# The first variation of half-plane distance at an ordinary slice
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} {γ : Measure ℝ} {s a c k h R T : ℝ}

def wedge (c k : ℝ) : Set Plane := {z | z.2 ∈ uIoc 0 (k*(z.1-c))}

theorem wedge_meas (c k : ℝ) : MeasurableSet (wedge c k) := by
  change MeasurableSet {z : Plane | min 0 (k*(z.1-c)) < z.2 ∧ z.2 ≤ max 0 (k*(z.1-c))}
  exact (measurableSet_lt (show Measurable (fun z : Plane => min 0 (k*(z.1-c))) by fun_prop)
    measurable_snd).inter (measurableSet_le measurable_snd
      (show Measurable (fun z : Plane => max 0 (k*(z.1-c))) by fun_prop))

theorem flat_graph (γ : Measure ℝ) [IsFiniteMeasure γ] (T : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) : flat γ T {z : Plane | f z.1 = z.2} = 0 := by
  rw [flat,Measure.prod_apply (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  have hh (x : ℝ) : slabTime T (Prod.mk x ⁻¹' {z : Plane | f z.1 = z.2}) = 0 := by
    apply measure_mono_null _ (measure_singleton (f x))
    exact fun _ h => Eq.symm h
  simp only [hh,lintegral_zero]

theorem wedge_boundary (γ : Measure ℝ) [IsFiniteMeasure γ] (c k T : ℝ) :
    flat γ T (frontier (wedge c k)) = 0 := by
  let f : ℝ → ℝ := fun x => min 0 (k*(x-c))
  let g : ℝ → ℝ := fun x => max 0 (k*(x-c))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  apply measure_mono_null _ (measure_union_null (flat_graph _ _ hf) (flat_graph _ _ hg))
  apply (frontier_inter_subset {z : Plane | f z.1 < z.2} {z : Plane | z.2 ≤ g z.1}).trans
  rintro z (h|h)
  · exact .inl (frontier_lt_subset_eq (hf.comp continuous_fst) continuous_snd h.1)
  exact .inr (Eq.symm (frontier_le_subset_eq continuous_snd (hg.comp continuous_fst) h.2))

theorem segment_in (hk : |k| = 1) (hx : |a| ≤ R) (ht : R+|c| ≤ T) :
    uIoc 0 (k*(a-c)) ⊆ Ioc (-T) T := by
  have hu := (abs_sub a c).trans ((add_le_add hx le_rfl).trans ht)
  have h₁ : |k*(a-c)| ≤ T := by rw [abs_mul,hk,one_mul]; exact hu
  have hp := (abs_nonneg _).trans hu
  exact Ioc_subset_Ioc (le_min (neg_nonpos.mpr hp) (abs_le.mp h₁).1)
    (max_le hp (abs_le.mp h₁).2)

theorem wedge_mass [IsFiniteMeasure γ] (hp : InBox γ R) (hk : |k| = 1) (ht : R+|c| ≤ T) :
    (flat γ T).real (wedge c k) = value γ c := by
  rw [flat,real_product_fibers _ _ (wedge_meas _ _),value]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  change (slabTime T).real (uIoc 0 (k*(x-c))) = |c-x|
  rw [slabTime,measureReal_restrict_apply measurableSet_uIoc,
    inter_eq_self_of_subset_left (segment_in hk (abs_le.mpr hx) ht),uIoc,
    Real.volume_real_Ioc,max_sub_min_eq_abs,sub_zero,abs_mul,hk,one_mul,
    max_eq_left (abs_nonneg _),abs_sub_comm]

theorem zoom_wedge (hp : HorizontalBound ρ R) (hk : |k| = 1) (ht : R + |c| ≤ T) (hh : 0 < h) :
    (zoom ρ s a T h).real (wedge c k) =
      turn ρ s a (s+k*h) (a-c*(k*h)) / h := by
  rw [zoom_apply ρ _ _ _ hh (wedge_meas _ _),inv_mul_eq_div]
  congr 1
  apply measureReal_congr
  filter_upwards [hp] with p hx
  change ((intercept s p-a)/h ∈ uIoc 0 (k*(p.1-c)) ∧
      p.1 ∈ (univ:Set ℝ) ∧ (intercept s p-a)/h ∈ Ioc (-T) T) ↔ _
  rw [and_iff_left_of_imp (fun h => ⟨mem_univ _,segment_in hk hx ht h⟩),
    mem_uIoc,mem_symmDiff,intercept,below_iff,below_iff,not_le,not_le,
    lt_div_iff₀ hh,div_le_iff₀ hh,lt_div_iff₀ hh,div_le_iff₀ hh]
  constructor
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · right; constructor <;> linarith only [h₁,h₂]
    left; constructor <;> linarith only [h₁,h₂]
  rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
  · right; constructor <;> linarith only [h₁,h₂]
  left; constructor <;> linarith only [h₁,h₂]

theorem turn_tangent [IsFiniteMeasure ρ] [IsFiniteMeasure γ]
    (hs : OrdinarySlice ρ s a γ) (hp : HorizontalBound ρ R) (hk : |k| = 1) (c : ℝ) :
    Tendsto (fun h => turn ρ s a (s+k*h) (a-c*(k*h)) / h) (𝓝[>] 0) (𝓝 (value γ c)) := by
  rw [← wedge_mass (ordinary_box hs hp) hk (le_refl (R+|c|))]
  apply ((hs.zoom_limit _).continuity_set (wedge_boundary _ _ _ _)).congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  exact zoom_wedge hp hk le_rfl hh

end Directions.Kinetic
