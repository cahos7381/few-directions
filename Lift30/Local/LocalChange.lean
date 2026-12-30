/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPoints
/-!
# Changing the marked time by one

The next normalizing matrix can be chosen over the same countable field.
The real change and its countable version agree up to one global factor.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.Projective

open Rank

variable {K : IntermediateField ℚ ℝ} {p p' : Profile} {s : ℤ}

def transition (K : IntermediateField ℚ ℝ) (p : Profile) : Matrix K :=
  let z := anchor (leader p) 1
  canonical (dir K p z.1) (dir K p z.2.1) (dir K p z.2.2)

theorem measurable_transition {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → Profile} (h : Source μ P) (K : IntermediateField ℚ ℝ) [NumberField K] :
    Measurable (fun ω => transition K (P ω)) := by
  have := countable_field K
  have hz := measurable_anchor (leader_set h) 1
  have hm {L : Ω → ℤ} (hl : Measurable L) :=
    measurable_watch (Y:=fun ω => dir K (P ω)) hl (measurable_dir h K)
  exact (measurable_of_countable (fun x : (K × K) × (K × K) × (K × K) =>
    canonical x.1 x.2.1 x.2.2)).comp
      ((hm hz.fst).prodMk ((hm hz.snd.fst).prodMk (hm hz.snd.snd)))

theorem Known.change_real (h : Known K p) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ v,
      act (extend K.val.toRingHom (transition K p)) (act (frame p 0) v) =
      a • act (frame p 1) v := by
  have hz := anchored h.leaders 1
  obtain ⟨ha,hb,hc⟩ := three hz
  have ht := triple_slope ha hb hc
  have h₁ := h.ray_of_active hz.1.1
  have h₂ := h.ray_of_active hz.2.1.1
  have h₃ := h.ray_of_active hz.2.2.1.1
  have hn := (triple_image K.val.toRingHom).mp ((ht.move (frame p 0)).rays h₁ h₂ h₃)
  unfold transition
  dsimp only
  rw [canonical_extend K.val.toRingHom hn]
  exact canonical_move ht (frame p 0) h₁ h₂ h₃

theorem Shifted.frame_eq (he : Shifted p p' s) (hv : Valid p) :
    ∃ b : ℝ, b ≠ 0 ∧ ∀ v,
      act (frame p' 0) (act (shear (p.T s)) v) = b • act (frame p s) v := by
  have hz := anchor_shift he.leaders 0
  rw [add_zero] at hz
  obtain ⟨ha,hb,hc⟩ := three (anchored hv.leaders s)
  have hx := chart_shift ha hb hc (p.T s)
  rw [← hz] at hx
  simpa only [frame,he.clock,translate,← hz] using hx

theorem Shifted.real (he : Shifted p p' 1) (h : Known K p) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v,
      act (frame p' 0) (act (shear (p.T 1)) v) =
        c • act (extend K.val.toRingHom (transition K p)) (act (frame p 0) v) := by
  obtain ⟨a,ha,ha'⟩ := h.change_real
  obtain ⟨b,hb,hb'⟩ := he.frame_eq h.toValid
  exact ⟨b/a,div_ne_zero hb ha,fun v => by
    rw [ha',hb',←mul_smul,div_mul_cancel₀ _ ha]⟩

theorem Shifted.ray (he : Shifted p p' 1) (h : Known K p) (h' : Known K p') (j : ℤ) :
    Ray (dir K p' j) (act (transition K p) (dir K p (1+j))) := by
  apply ray_of_image K.val.toRingHom
  rw [← act_extend]
  apply (h'.ray j).trans
  apply Ray.trans _ ((h.ray (1+j)).symm.transform _)
  obtain ⟨c,hc,hc'⟩ := he.real h
  exact ⟨c,hc,by rw [he.clock,fill_shift he.labels,←shear_slope,hc']⟩

end Directions.BandGap.Lift.Projective
