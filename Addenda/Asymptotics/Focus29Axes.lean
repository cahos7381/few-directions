module

public import Addenda.Asymptotics.Focus29Relative
public import Addenda.Asymptotics.SlopeCopyRank
public import Directions.Reduction.BandGapCloudNormal

/-!
# Triangular normalization preserves relative spacing

Use the original horizontal coordinate as the first axis of the
whitening map. The transformation of all real slopes is increasing affine.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Turn.Copy

variable {P : Finset ℂ} {F : PlaneMap} {u v : ℝ}

structure Axes (P : Finset ℂ) (F : PlaneMap) (u v : ℝ) : Prop where
  positive : 0 < u
  graph : Drawing P F (fun d => u*(d-v))
  horizontal : ∀ x y : ℂ, x.re < y.re → (F x).re < (F y).re
  normal : Isotropic (P.image F)

theorem axes (hs : Wiring.Regular P) (hn : 2 < P.card) :
    ∃ (F : PlaneMap) (u v : ℝ), Axes P F u v := by
  have hp : P.Nonempty := card_pos.mp (by omega)
  have hx := horiz_mass hs hn
  have hy := residual_mass hs.gen hn (regression P)
  have ha := axisScale_pos hp hx
  have hb := axisScale_pos hp hy
  obtain ⟨F,hf,hg⟩ := triangular_axes P ha hb (regression P)
  have hi : Isotropic (P.image F) := by
    intro u hu
    refine ⟨image_center hp u hf hg, ?_⟩
    rw [mass, sum_image F.injective.injOn, card_image_of_injective _ F.injective]
    simp_rw [image_coordinates u hf hg]
    exact white_projection hx hy (residual_orthogonal hs hn) u hu
  have horiz' (x y : ℂ) (hh : x.re < y.re) : (F x).re < (F y).re := by
    rw [hf,hf,horiz,horiz]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hh _) ha
  let u := axisScale P (residual P (regression P)) / axisScale P (horiz P)
  have hu : 0 < u := div_pos hb ha
  have he (x y : ℂ) (h : x.re < y.re) :
      slope (F x) (F y) = u*(slope x y-regression P) := by
    rw [slope_eq (horiz' x y h),slope_eq h,hf,hf,hg,hg]
    have hx' := sub_pos.mpr h
    have hh : horiz P y-horiz P x = y.re-x.re := sub_sub_sub_cancel_right _ _ _
    have hv : residual P (regression P) y-residual P (regression P) x =
        y.im-x.im-regression P*(y.re-x.re) := by unfold residual vert horiz; ring
    unfold u
    rw [← mul_sub,← mul_sub,hv,hh]
    field_simp
  refine ⟨F,u,regression P,hu,⟨hs,preserve_separation hs ha hf,F.injective.injOn,?_,?_⟩,
    horiz',hi⟩
  · intro a _ b _ h
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right h _) hu
  intro x hx y hy hne
  rcases (hs.re_ne hx hy hne).lt_or_gt with h|h
  · exact he x y h
  rw [slope_symm,slope_symm x]
  exact he y x h

theorem Axes.entry (h : Axes P F u v) {i : ℕ} (hi : i < (slopeSet P).card) :
    dir (slopeSet (P.image F)) i = u*(dir (slopeSet P) i-v) := by
  obtain ⟨h₁,h₂⟩ := dir_spec hi
  have hh : u*(dir (slopeSet P) i-v) ∈ slopeSet (P.image F) := by
    rw [h.graph.slopes]
    exact mem_image_of_mem _ h₁
  have hw := h.graph.rank h₁
  rw [h₂] at hw
  exact (congrArg (dir (slopeSet (P.image F))) hw.symm).trans (dir_rank hh)

theorem Axes.good (h : Axes P F u v) {d : ℝ} (hd : d ∈ slopeSet P)
    {r L M K : ℕ}
    (hg : Good (slopeSet (P.image F)) (u*(d-v)) r L M K) :
    Good (slopeSet P) d r L M K := by
  have hc : (slopeSet (P.image F)).card = (slopeSet P).card := by
    rw [h.graph.slopes,card_image_of_injOn h.graph.inc.injOn]
  obtain ⟨p,hp,ht⟩ := hg
  have hr := h.graph.rank hd
  simp only [Burst.Index,hc,hr] at hp
  refine ⟨p,hp,(Robust.scale_iff h.positive).mp ?_⟩
  convert ht using 1
  funext j
  unfold delta
  rw [h.entry (hp j).1,h.entry (Nat.lt_of_succ_lt (hp j).1)]
  ring

end Directions.BandGap.Escape28.Clock.Focus
