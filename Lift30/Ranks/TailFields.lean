/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailStationary

/-!
# All real number fields on a single conull event
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Polynomial IntermediateField MeasureTheory Directions.LatticeGap

private def recordPoly (p : ℚ[X]) := p.support.image fun i => (i,p.coeff i)

private theorem recordPoly_injective : Function.Injective recordPoly := by
  have key (p q : ℚ[X]) (he : recordPoly p = recordPoly q) (i : ℕ) (hi : p.coeff i ≠ 0) :
      p.coeff i = q.coeff i := by
    have hm : (i,p.coeff i) ∈ recordPoly q := he ▸ mem_image_of_mem
      (fun j => (j,p.coeff j)) (mem_support_iff.mpr hi)
    obtain ⟨j,_,hh⟩ := mem_image.mp hm
    have hij : j = i := congrArg Prod.fst hh
    subst j
    exact (congrArg Prod.snd hh).symm
  intro p q he
  ext i
  by_cases hi : p.coeff i = 0
  · by_cases hj : q.coeff i = 0
    · exact hi.trans hj.symm
    exact (key q p he.symm i hj).symm
  exact key p q he i hi

theorem algebraics_countable : {x : ℝ | IsAlgebraic ℚ x}.Countable := by
  let : Countable ℚ[X] := recordPoly_injective.countable
  let R (p : ℚ[X]) := ((p.aroots ℝ).toFinset : Set ℝ)
  have hc : (⋃ p : ℚ[X], R p).Countable :=
    Set.countable_iUnion fun p => (Finset.finite_toSet _).countable
  apply hc.mono
  intro x hx
  obtain ⟨p,hp,he⟩ := hx
  exact Set.mem_iUnion.mpr ⟨p,Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,he⟩)⟩

abbrev RealFields := {L : IntermediateField ℚ ℝ // NumberField L}

theorem count_fields : Countable RealFields := by
  let A := {x : ℝ | IsAlgebraic ℚ x}
  let : Countable A := Set.countable_coe_iff.mpr algebraics_countable
  refine (Set.countable_coe_iff (s:={L : IntermediateField ℚ ℝ | NumberField L})).mpr ?_
  apply (Set.countable_range (fun x : A => adjoin ℚ ({x.val} : Set ℝ))).mono
  intro L hL
  let : NumberField L := hL
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ L
  have ha : IsAlgebraic ℚ (L.val x) :=
    IsAlgebraic.algHom L.val (Algebra.IsAlgebraic.isAlgebraic x)
  refine ⟨⟨_,ha⟩,?_⟩
  change adjoin ℚ ({L.val x} : Set ℝ) = L
  rw [← Set.image_singleton,← adjoin_map,hx,IntermediateField.map_top,fieldRange_val]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {g : Ω → Grid ℤ} {v u : Ω → ℤ → ℝ}

theorem Process.exclude_all (h : Process μ g v u) :
    ∀ᵐ ω ∂μ, ∀ L : IntermediateField ℚ ℝ, ∀ [NumberField L],
      ∀ (τ : ℤ → ℝ) (Q : ℤ → L × L) (C : Chart) (t : ℂ),
        RankInput (g ω) (v ω) (u ω) τ →
        Represents L.val Q (v ω) (u ω) C t →
        FiniteLimits Q → ArchLimits Q L.val → False := by
  let : Countable RealFields := count_fields
  have he : ∀ᵐ ω ∂μ, ∀ L : RealFields, let _ := L.property
      ∀ (τ : ℤ → ℝ) (Q : ℤ → L.val × L.val) (C : Chart) (t : ℂ),
        RankInput (g ω) (v ω) (u ω) τ →
        Represents L.val.val Q (v ω) (u ω) C t →
        FiniteLimits Q → ArchLimits Q L.val.val → False := by
    apply ae_all_iff.mpr
    intro L
    let := L.property
    exact h.exclude L.val.val
  filter_upwards [he] with ω hω L hL
  exact hω ⟨L,hL⟩

end Directions.BandGap.Lift.Tail
