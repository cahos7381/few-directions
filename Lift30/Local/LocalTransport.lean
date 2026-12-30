/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalChange
/-!
# Spatial and temporal transport over the countable field
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.BandGap.Lift.Projective

open Rank

variable {K : IntermediateField ℚ ℝ} {p p' : Profile}

theorem Known.space (h : Known K p) (h' : Known K p') (he : Shifted p p' 0)
    (h₀ : p.T 0 = 0) (a : ℤ) (hm : ∀ i, xy p' i - xy p' 0 = xy p (i+a) - xy p a) :
    (∀ j, dir K p' j = dir K p j) ∧ transition K p' = transition K p ∧
    ∃ c : K, c ≠ 0 ∧ ∀ i, point K p' i = c • (point K p (i+a) - point K p a) := by
  have hl : active p' = active p :=
    funext fun i => propext (by simpa only [zero_add] using he.labels i)
  have ht : p'.T = p.T := funext fun i => by rw [he.clock,h₀,zero_add,sub_zero]
  have hd := shift_dir K hl ht
  have hh := leader_eq hl ht
  refine ⟨hd,by simp only [transition,hh,hd],?_⟩
  have hf : frame p' 0 = frame p 0 := by simp only [frame,hh,ht]
  obtain ⟨x,hx,hX⟩ := h.recover
  obtain ⟨y,hy,hY⟩ := h'.recover
  apply descend K.val.toRingHom (div_ne_zero hy hx) _ (i:=1)
  · exact (h.read (by omega : 1+a ≠ a)).nonzero (dir_ne K p _)
  intro i
  rw [hY,hm,hf,image_sub,hX,hX,← smul_sub,← act_sub,sub_sub_sub_cancel_right,
    ← mul_smul,div_mul_cancel₀ _ hx]

theorem Known.time (h : Known K p) (h' : Known K p') (he : Shifted p p' 1)
    (e : ℤ → ℤ) (hm : ∀ i,
      xy p' (e i) - xy p' (e 0) = act (shear (p.T 1)) (xy p i - xy p 0)) :
    (∀ j, Ray (dir K p' j) (act (transition K p) (dir K p (1+j)))) ∧
    ∃ (c : K) (b : K × K), c ≠ 0 ∧ ∀ i,
      point K p' (e i) = c • act (transition K p) (point K p i) + b := by
  refine ⟨he.ray h h',?_⟩
  obtain ⟨x,hx,hX⟩ := h.recover
  obtain ⟨y,hy,hY⟩ := h'.recover
  obtain ⟨a,ha,hA⟩ := he.real h
  have hi : ∀ i, image K.val.toRingHom (point K p' (e i) - point K p' (e 0)) =
      (y*a/x) • image K.val.toRingHom (act (transition K p) (point K p i)) := by
    intro i
    rw [image_sub,hY,hY,← smul_sub,←act_sub,sub_sub_sub_cancel_right,hm,hA,
      ← act_extend,hX,act_smul,←mul_smul,←mul_smul,div_mul_cancel₀ _ hx]
  obtain ⟨c,hc,hc'⟩ := descend K.val.toRingHom (div_ne_zero (mul_ne_zero hy ha) hx)
    (x:=fun i => point K p' (e i) - point K p' (e 0))
    (y:=fun i => act (transition K p) (point K p i)) hi
    (i:=1) ((act_ne ..).mpr (one_ne K p))
  exact ⟨c,_,hc,fun i => sub_eq_iff_eq_add.mp (hc' i)⟩

end Directions.BandGap.Lift.Projective
