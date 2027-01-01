/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WildMarker

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Row
variable {L : ℝ}

open Directions.LatticeGap

def marked (L : ℝ) (x : State B) := marker x L 0
def short (x : State B) (L : ℝ) (i : ℤ) := (marker x L i:ℝ)
def values (ξ : ProbabilityMeasure Speed) : ProbabilityMeasure ℝ := ξ.map Subtype.val

theorem mark_formula (x : State B) (L : ℝ) (i : ℤ) :
    marker x L i = marked L ((system B).space.move i x) := by
  rw [marked,mark_space,zero_add]

structure BandLaw (x : State B) (L : ℝ) (ξ : ProbabilityMeasure Speed) : Prop
    extends Anchored x where
  twoWay : TwoWay (system B).space (marked L) x ξ
  supported : ∀ i, marker x L i ∈ (ξ:Measure Speed).support
  null : NullSingletonClass (ξ:Measure Speed)

theorem band_law [IsFiniteMeasure μ] (h : (system B).Stationary μ)
    (hi : ∀ᵐ x ∂μ, Intact x) (L : ℝ) :
    ∃ η : State B → ProbabilityMeasure Speed,
      SpatialLaw μ (system B).space (marked L) η ∧ ∀ᵐ x ∂μ, BandLaw x L (η x) := by
  have hp : (system B).space.Preserves μ := h.space
  have hm : Measurable (marked (B:=B) L) := marker_measurable h L 0
  let : Nonempty Speed := ⟨⟨0,by norm_num [Speed]⟩⟩
  obtain ⟨η,hη⟩ := spatial_law hp hm
  have hd : ∀ᵐ x ∂μ, Injective (fun i : ℕ => id (marked L ((system B).space.pos^[i] x))) := by
    filter_upwards [hi] with x hx i k he
    simp only [id_eq,←(system B).space.nat_move,←mark_formula] at he
    exact Int.ofNat_injective (hx.mark_injective L he)
  have hs : ∀ᵐ x ∂μ, ∀ i, marker x L i ∈ (η x:Measure Speed).support := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(h.space i).quasiMeasurePreserving.ae hη.root] with x hx
    rw [hη.fixed,←mark_formula] at hx
    exact hx
  refine ⟨η,hη,?_⟩
  filter_upwards [anchored h hi,hη.convergence,hs,hη.diffuse hp hm continuous_id hd]
    with x hx hr hs hn
  exact ⟨hx,hr,hs,⟨fun y => measure_eq_zero_iff_ae_notMem.mpr (hn y)⟩⟩

variable {ξ : ProbabilityMeasure Speed}
namespace BandLaw

theorem row (h : BandLaw x L ξ) : RowLaw (marker x L) (ξ:Measure Speed) := by
  apply RowLaw.of_birkhoff (T := (system B).space.pos) (S := (system B).space.neg)
    (ω:=x) (f:=marked L)
  · intro g
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [integral_orbitLaw] using
      ProbabilityMeasure.tendsto_integral_of_compactSpace g h.twoWay.pos
  · intro g
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [integral_orbitLaw] using
      ProbabilityMeasure.tendsto_integral_of_compactSpace g h.twoWay.neg
  · intro i
    rw [mark_formula,(system B).space.nat_move]
  intro i
  rw [mark_formula,(system B).space.neg_move]

def spatial (h : BandLaw x L ξ) : Spatial (short x L) Speed :=
  Spatial.of_speed (fun _ => rfl) h.null h.row

theorem null_values (h : BandLaw x L ξ) : NullSingletonClass (values ξ : Measure ℝ) := by
  rw [values,ProbabilityMeasure.toMeasure_map]
  exact h.spatial.diffuse

theorem root (h : BandLaw x L ξ) (i : ℤ) : short x L i ∈ h.spatial.ξ.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V,hV,ho,hi⟩ := mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hV)
  change 0 < ((ξ : Measure Speed).map Subtype.val) V
  rw [Measure.map_apply measurable_subtypeVal ho.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp (h.supported i) _
    (continuous_subtypeVal.continuousAt (ho.mem_nhds hi))

theorem rank (h : BandLaw x L ξ) :
    Tendsto (rankLaw (short x L)) atTop (𝓝 (values ξ)) := by
  have hh : TwoWay (system B).space (Subtype.val ∘ marked L) x (values ξ) :=
    ⟨orbit_proj h.twoWay.pos continuous_subtypeVal,orbit_proj h.twoWay.neg continuous_subtypeVal⟩
  exact hh.centered (fun i => congrArg Subtype.val (mark_formula x L i))

theorem diffuse (h : BandLaw x L ξ) : Diffuse (short x L) := by
  let := h.null_values
  exact diffuse_of_rankLaw h.rank

end BandLaw
end Drawing
end Directions.BandGap.Lift.Rank.Wild
