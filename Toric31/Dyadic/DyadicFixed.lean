/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicBinary

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Transfer

namespace Dyadic

open Fibres Levels Label
open scoped Topology
variable {d n k s : ℕ} {x : Fin (d+1) → ℂ}

variable {P : Plan d n}

variable {m : ℕ} {T : Finset Point}

theorem Binary.real (h : Binary T) : RealModel.RealTemplate T := by
  intro p hp
  obtain ⟨a,b,rfl⟩ := h.rational p hp
  simp

theorem Binary.pos (h : Binary T) : ∀ p∈T,0<p.2.re := by
  intro p hp
  obtain ⟨b,hb⟩ := (h p hp).2
  rw [hb,show (2:ℂ)^b=((2:ℝ)^b:ℝ) by simp,Complex.ofReal_re]
  positivity

theorem Binary.external (h : Binary T) : ∀ p∈T,p.2≠0 := by
  intro p hp
  obtain ⟨b,hb⟩ := (h p hp).2
  rw [hb]
  exact pow_ne_zero _ (by norm_num)

theorem Binary.active (h : Binary T) (hn : ¬Flat T) : Admissible T := by
  obtain ⟨V,rfl⟩ := Free.cartesian_lift h.real
  have hr : RealModel.Cartesian.Raised V := by
    refine ⟨fun w hw => h.pos _ (mem_image_of_mem _ hw),?_⟩
    unfold Flat at hn
    push Not at hn
    obtain ⟨p,hp,z,hz,w,hw,hv⟩ := hn
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
    refine ⟨p,hp',z,hz',w,hw',?_⟩
    unfold determinant RealModel.liftPoint at hv
    dsimp only at hv
    exact_mod_cast sub_ne_zero.mp hv
  exact (RealModel.Cartesian.raised_iff.mp hr).2

theorem Binary.algebraic (h : Binary T) (p : Point) (hp : p∈T) (z : Point) (hz : z∈T) :
    IsAlgebraic ℚ (p.2/z.2) := by
  obtain ⟨a,b,rfl⟩ := h.rational p hp
  obtain ⟨c,e,rfl⟩ := h.rational z hz
  simpa only [Rat.cast_div] using isAlgebraic_ratCast ℚ (A:=ℂ) (b/e)

theorem Binary.fixed (h : Binary T) (hd : 1≤d) : Free.limitAt T d 0 := by
  by_cases ht : Admissible T
  · obtain ⟨s,q,p,hh,hu⟩ := GrowthTypes.classification ht
    have hs : s=0 := by
      by_contra hs
      let i : Fin s := ⟨0,Nat.pos_of_ne_zero hs⟩
      obtain ⟨w,hw,hi⟩ := hh.realized i
      apply hh.independent.transcendental i
      rw [←hi]
      exact h.algebraic _ hh.anchor _ hw
    subst s
    rcases hu with ⟨_,hl⟩|⟨_,hl⟩
    · exact Free.strict_decay hl hd
    by_cases he : 0+1=d
    · subst d;exact Free.uncorrected hl
    exact Free.strict_decay hl (by omega)
  exact Free.inactive h.external ht hd


end Dyadic

end Transfer

end ComplexGap

end Directions.Critical
