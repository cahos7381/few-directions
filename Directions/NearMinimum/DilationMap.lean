module

public import Directions.NearMinimum.DilationLayer

/-!
# Relative homotheties and a bound on the second moment of the number of matches
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}

def ratio (s : ℂ → ℝ) (e : ℂ × ℂ) := s e.1 / s e.2

def relative (s : ℂ → ℝ) (e : ℂ × ℂ) : ℝ × ℂ :=
  (ratio s e, e.1 - ratio s e • e.2)

def act (f : ℝ × ℂ) (x : ℂ) := f.1 • x + f.2

def source (P : Finset ℂ) (f : ℝ × ℂ) := P.filter (fun x => act f x ∈ P)

theorem linked (hx : s x ≠ 0)
    (he : view s (x,p) = view s (y,q)) : act (relative s (x,y)) q = p := by
  have h := congrArg (fun u : ℂ => s x • u) he
  simp only [view,smul_inv_smul₀ hx,smul_smul,←div_eq_mul_inv] at h
  simp only [act,relative,ratio]
  rw [smul_sub] at h
  linear_combination (norm:=abel) -h

theorem diff (f : ℝ × ℂ) (p q : ℂ) : act f q - act f p = f.1 • (q-p) := by
  rw [act,act,add_sub_add_right_eq_sub,smul_sub]

theorem ray_unique (hp : General P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hab : α ≠ 0) (hbc : β ≠ 0) (hu : u ≠ 0) (he : y-x = α • u) (hf : z-x = β • u) :
    y = z := by
  have h₁ : y ≠ x := sub_ne_zero.mp (he.symm ▸ smul_ne_zero hab hu)
  have h₂ : z ≠ x := sub_ne_zero.mp (hf.symm ▸ smul_ne_zero hbc hu)
  by_contra hn
  apply hp x hx y hy z hz h₁.symm h₂.symm hn
  rw [collinear_iff_code h₁.symm h₂.symm,he,hf,code_smul _ hab,code_smul _ hbc]

theorem match_unique {g : ℝ × ℂ} (hp : General P) (hf : f.1 ≠ 0) (hg : g.1 ≠ 0)
    (he : (p,q) ∈ (source P f).offDiag) (he' : (p,q) ∈ (source P g).offDiag)
    (hm : act f p = act g p) : f = g := by
  obtain ⟨ha,hb,hd⟩ := mem_offDiag.mp he
  have h₁ : act f q = act g q := ray_unique hp (mem_filter.mp ha).2
    (mem_filter.mp hb).2 (mem_filter.mp (mem_offDiag.mp he').2.1).2 hf hg
    (sub_ne_zero.mpr hd.symm) (diff f p q) (by rw [hm,diff])
  have h₂ : f.1=g.1 := smul_left_injective ℝ (sub_ne_zero.mpr hd.symm)
    (by change f.1 • (q-p) = g.1 • (q-p);rw [←diff f,←diff g,h₁,hm])
  exact Prod.ext h₂ (add_left_cancel (show f.1 • p + f.2=f.1 • p + g.2 by
    conv_rhs => rw [h₂]
    exact hm))

end Dilations

end Directions
