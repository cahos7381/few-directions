/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleNear

/-!
# Collinear exceptions to the estimate for cross directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {D' : Finset ℝ} {s r : ℝ}

theorem chord_equation (h : x.re ≠ y.re) :
    slope x y*(y.re-x.re) = y.im-x.im := by
  unfold Directions.slope
  rw [chart_slope (show (y-x).re ≠ 0 from sub_ne_zero.mpr h.symm)]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)

theorem chord_level (h : x.re ≠ y.re) : slope x y = s ↔ level s x = level s y := by
  have h₁ := chord_equation h
  unfold level
  constructor
  · rintro rfl;linarith
  intro he
  apply mul_right_cancel₀ (sub_ne_zero.mpr h.symm)
  linarith

theorem level_line (hc : Rank.Projection.Clean P) (h : Collinear ℝ (P : Set ℂ))
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    ∀ z ∈ P, level (slope x y) z = level (slope x y) x := by
  intro z hz
  by_cases hxz : x = z
  · rw [hxz]
  have h₁ : Collinear ℝ ({x,y,z} : Set ℂ) := by
    apply h.subset
    intro q hq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl|rfl|rfl <;> assumption
  exact ((chord_level (hc.re_ne hx hz hxz)).mp
    (congrArg chart ((collinear_iff_code hne hxz).mp h₁).symm)).symm

def Cross (X Y : Finset ℂ) (D' : Finset ℝ) :=
  ∀ x ∈ X, ∀ y ∈ Y, x.re ≠ y.re ∧ slope x y ∈ D'

theorem Cross.flip (h : Cross X Y D') : Cross Y X D' := by
  intro y hy x hx
  obtain ⟨h₁,h₂⟩ := h x hx y hy
  exact ⟨h₁.symm,(slope_symm x y) ▸ h₂⟩

def SingleChord (X Y : Finset ℂ) (D' : Finset ℝ) :=
  ∃ d ∈ D', ∃ r, ∀ p ∈ X ∪ Y, level d p = r

theorem SingleChord.flip (h : SingleChord X Y D') : SingleChord Y X D' := by
  unfold SingleChord;rw [union_comm];exact h

theorem Cross.contact (h : Cross X Y D') (hx : D'.card < X.card)
    (hy : y ∈ Y) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ ∃ t ∈ D', level t u = level t y ∧
      level t v = level t y := by
  obtain ⟨u,hu,v,hv,huv,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun p => slope p y) hx (fun p hp => (h p hp y hy).2)
  exact ⟨u,hu,v,hv,huv,_,(h v hv y hy).2,
    (chord_level (h u hu y hy).1).mp he,(chord_level (h v hv y hy).1).mp rfl⟩

theorem Cross.propagate (h : Cross X Y D') (hc : Rank.Projection.Clean X)
    (hx : D'.card < X.card) (hs : ∀ p ∈ X, level s p = r) (hy : y ∈ Y) :
    level s y = r := by
  obtain ⟨u,hu,v,hv,huv,t,_,h₁,h₂⟩ := h.contact hx hy
  have h (r : ℝ) := @chord_level u v r (hc.re_ne hu hv huv)
  have hts : t = s :=
    ((h t).mpr (h₁.trans h₂.symm)).symm.trans ((h s).mpr ((hs _ hu).trans (hs _ hv).symm))
  exact (hts ▸ h₁.symm : level s y = level s u).trans (hs _ hu)

theorem Cross.common (h : Cross X Y D')
    (hc : Rank.Projection.Clean X) (hc' : Rank.Projection.Clean Y)
    (hy : D'.card < Y.card) (hn : ¬LineBound X D'.card) : SingleChord X Y D' := by
  unfold LineBound at hn
  push Not at hn
  obtain ⟨Q,hq,hl,hg⟩ := hn
  obtain ⟨y,hy'⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hy)
  have hh : Cross Q Y D' := fun p hp => h p (hq hp)
  obtain ⟨u,hu,v,hv,huv,t,ht,h₁,h₂⟩ := hh.contact hg hy'
  have hcq : Rank.Projection.Clean Q := ⟨fun _ hp _ hq' => hc.sep (hq hp) (hq hq')⟩
  have he := level_line hcq hl hu hv huv
  rw [(chord_level (hcq.re_ne hu hv huv)).mpr (h₁.trans h₂.symm)] at he
  have he' : ∀ p ∈ Y, level t p = level t u :=
    fun _ hp => hh.propagate hcq hg he hp
  refine ⟨t,ht,level t u,fun p hp => ?_⟩
  rcases mem_union.mp hp with hx|hy'
  · exact h.flip.propagate hc' hy he' hx
  exact he' p hy'

end Directions.BandGap.Lift.Angles
