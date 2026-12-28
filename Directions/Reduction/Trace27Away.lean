module

public import Directions.Reduction.Trace27Residual

/-!
# A punctured transverse trace supplies its own observers
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {s b : ℝ} {X : Set ℝ}

def AwayTrace (ρ : Measure (ℝ × ℝ)) (s b : ℝ) (γ : Measure ℝ) : Prop :=
  ∀ X : Set ℝ, Horizon X → (∃ t : ℝ, 0 < t ∧ ∀ x ∈ X, t ≤ |x|) →
    γ X < ⊤ ∧ DensityAt (projected ρ s X) b (γ.real X)

abbrev PositiveRat := {t : ℚ // 0 < (t : ℝ)}

def tailMinus (t : PositiveRat) := Iic (-(t.val:ℝ))
def tailPlus (t : PositiveRat) := Ioi (t.val:ℝ)

theorem horizon_minus (t : PositiveRat) : Horizon (tailMinus t) :=
  Or.inr (Or.inr (Or.inl ⟨-t.val, by simp [tailMinus]⟩))

theorem horizon_plus (t : PositiveRat) : Horizon (tailPlus t) :=
  Or.inr (Or.inr (Or.inr ⟨t.val,rfl⟩))

theorem horizon_inter_minus (hx : Horizon X) (t : PositiveRat) : Horizon (X ∩ tailMinus t) := by
  rcases hx with rfl|⟨a,b,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · simpa using horizon_minus t
  · refine Or.inr (Or.inl ⟨a,min b (-t.val),?_⟩)
    simp only [tailMinus,Ioc_inter_Iic,Rat.cast_min,Rat.cast_neg]
  · refine Or.inr (Or.inr (Or.inl ⟨min a (-t.val),?_⟩))
    simp only [tailMinus,Iic_inter_Iic,Rat.cast_min,Rat.cast_neg]
  · refine Or.inr (Or.inl ⟨a,-t.val,?_⟩)
    simp only [tailMinus,Ioi_inter_Iic,Rat.cast_neg]

theorem horizon_inter_plus (hx : Horizon X) (t : PositiveRat) : Horizon (X ∩ tailPlus t) := by
  rcases hx with rfl|⟨a,b,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · simpa using horizon_plus t
  · refine Or.inr (Or.inl ⟨max a t.val,b,?_⟩)
    simp only [tailPlus,Ioc_inter_Ioi,Rat.cast_max]
  · exact Or.inr (Or.inl ⟨t.val,a,Iic_inter_Ioi⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨max a t.val,?_⟩))
    simp only [tailPlus,Ioi_inter_Ioi,Rat.cast_max]

theorem away_minus (t : PositiveRat) (hx : X ⊆ tailMinus t) :
    ∃ u : ℝ, 0 < u ∧ ∀ x ∈ X, u ≤ |x| := by
  refine ⟨t.val,t.property,fun x h => ?_⟩
  have hh : x ≤ -(t.val:ℝ) := hx h
  linarith only [hh,neg_le_abs x]

theorem away_plus (t : PositiveRat) (hx : X ⊆ tailPlus t) :
    ∃ u : ℝ, 0 < u ∧ ∀ x ∈ X, u ≤ |x| :=
  ⟨t.val,t.property,fun x h => (le_of_lt (hx h : (t.val:ℝ) < x)).trans (le_abs_self _)⟩

theorem tail_cover :
    ({0} : Set ℝ)ᶜ ⊆ (⋃ t,tailMinus t) ∪ (⋃ t,tailPlus t) := by
  intro x hx
  change x ≠ 0 at hx
  rcases lt_or_gt_of_ne hx with hn|hp
  · obtain ⟨t,ht,hh⟩ := exists_rat_btwn (show 0 < -x by linarith)
    exact Or.inl (mem_iUnion.mpr ⟨⟨t,ht⟩,(show x ≤ -(t:ℝ) by linarith)⟩)
  · obtain ⟨t,ht,hh⟩ := exists_rat_btwn hp
    exact Or.inr (mem_iUnion.mpr ⟨⟨t,ht⟩,hh⟩)

theorem AwayTrace.anchored [IsFiniteMeasure ρ] (ha : AwayTrace ρ s b γ)
    (hpos : γ ({0} : Set ℝ)ᶜ ≠ 0) : Anchored ρ s b := by
  have hex : ∃ t : PositiveRat, γ (tailMinus t) ≠ 0 ∨ γ (tailPlus t) ≠ 0 := by
    by_contra! hn
    exact hpos (measure_mono_null tail_cover (measure_union_null
      (measure_iUnion_null fun t => (hn t).1) (measure_iUnion_null fun t => (hn t).2)))
  obtain ⟨t,ht⟩ := hex
  let r := (t.val:ℝ)
  have hr : 0 < r := t.property
  have he : 2 / (4/r) = r/2 := by field_simp; norm_num
  rcases ht with hn|hn
  · obtain ⟨hf,hd⟩ := ha _ (horizon_minus t) (away_minus t Subset.rfl)
    refine ⟨tailMinus t,4/r,r/2,γ.real (tailMinus t),horizon_minus t,by positivity,
      by positivity,ENNReal.toReal_pos hn hf.ne,?_,bandMass_limit hd⟩
    rw [he]
    intro x hx y hy
    change y ≤ -r at hy
    linarith only [hx.1,hy,le_abs_self (x-y)]
  · obtain ⟨hf,hd⟩ := ha _ (horizon_plus t) (away_plus t Subset.rfl)
    refine ⟨tailPlus t,4/r,r/2,γ.real (tailPlus t),horizon_plus t,by positivity,
      by positivity,ENNReal.toReal_pos hn hf.ne,?_,bandMass_limit hd⟩
    rw [he]
    intro x hx y hy
    change r < y at hy
    linarith only [hx.2,hy,neg_le_abs (x-y)]

end Trace
end Directions
