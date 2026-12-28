module

public import Directions.Margin.Sift27Views

/-!
# Five recorded directions determine a normalized displacement
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}
variable {s : ℂ → ℂ} {x' y' z' : ℂ}
open Dilations

abbrev Five := ℂ × ℂ × ℂ × ℂ × ℂ

def word (x u y z : ℂ) : Five :=
  (code (z-x),code (y-x),code (z-y),code (z-u),code (y-u))

def words (D : Finset ℂ) : Finset Five := D ×ˢ D ×ˢ D ×ˢ D ×ˢ D

theorem words_card (D : Finset ℂ) : (words D).card = D.card^5 := by
  simp only [words,card_product]; ring

structure Frame (P : Finset ℂ) (x u y z : ℂ) : Prop where
  left : x ∈ P
  move : u ∈ P
  right : y ∈ P
  extra : z ∈ P
  xu : x ≠ u
  xy : x ≠ y
  xz : x ≠ z
  uy : u ≠ y
  uz : u ≠ z
  yz : y ≠ z

theorem pin_at (hg : General P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxy' : x' ≠ y') (hxz' : x' ≠ z')
    (h₁ : code (z'-x') = code (z-x)) (h₂ : code (y'-x') = code (y-x))
    (h₃ : z'-y' = k • (z-y)) :
    y'-x' = k • (y-x) := by
  have hd := hg.turn_ne hx hz hy hxz hxy hyz.symm
  exact (triangle_pin hd h₁ h₂ (sub_ne_zero.mpr hxz'.symm) (sub_ne_zero.mpr hxy'.symm)
    (by rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,h₃])).2

theorem frame_view (hg : General P) (h : Frame P x (s x) y z)
    (h' : Frame P x' (s x') y' z') (he : word x' (s x') y' z' = word x (s x) y z) :
    view (signed s) (x',y') = view (signed s) (x,y) := by
  simp only [word,Prod.mk.injEq] at he
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he
  obtain ⟨k,hk,hscale⟩ := parallel_factor h₃
    (sub_ne_zero.mpr h'.yz.symm) (sub_ne_zero.mpr h.yz.symm)
  have hy := pin_at hg h.left h.right h.extra h.xy h.xz h.yz h'.xy h'.xz h₁ h₂ hscale
  have hu := pin_at hg h.move h.right h.extra h.uy h.uz h.yz h'.uy h'.uz h₄ h₅ hscale
  apply view_equal hk h.xu.symm hy
  rw [show s x'-x'=(y'-x')-(y'-s x') by ring,hy,hu,← smul_sub]
  congr 1
  ring

end Directions.BandGap.Sift
