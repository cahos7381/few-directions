/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryProject

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! Commutator translations from a sparse direction in parameter space. -/

variable {A B : Finset ℝ} {S : Finset ℂ} {r s : ℕ}
  {f g : ℝ → ℝ} {a b q t : ℝ}

def Moves (A : Finset ℝ) (s : ℕ) (B : Finset ℝ) : Prop :=
  ∀ t∈B, Near A s (fun x => x+t)

theorem shift (hf : Near A r f) (hg : Near A s g) (hs : Function.Surjective g)
    (h : ∀ x, f x = g x + t) : Near A (r+s) (fun x => x+t) := by
  let e := Equiv.ofBijective g ⟨hg.1,hs⟩
  have he := hg.inv (g := e.symm) e.symm_apply_apply e.apply_symm_apply
  have hu : f ∘ e.symm = fun x => x+t := by
    funext x
    rw [Function.comp_apply,h]
    exact congrArg (· + t) (e.apply_symm_apply x)
  rw [←hu]
  exact hf.comp he

theorem onto (hq : q ≠ 0) (b : ℝ) : Function.Surjective (fun x : ℝ => q*x+b) := by
  intro y
  exact ⟨(y-b)/q,by dsimp only; rw [mul_div_cancel₀ _ hq,sub_add_cancel]⟩

theorem seed (hn : ∀ z∈S,z.re≠0)
    (hb : ∀ z∈S,Near A r (fun x => z.re*x+z.im))
    (hnc : ¬Collinear ℝ (S : Set ℂ)) :
    ∃ B : Finset ℝ, Moves A (6*r) B ∧ S.card ≤ 3*(B.card-1) := by
  obtain ⟨u,hu,v,hv,_,ht⟩ := large_image hnc
  let H : ℝ → ℝ := fun x => ((u.re*x+u.im)-v.im)/v.re
  have hv' := hn _ hv
  have hvi := (hb _ hv).inv (g := fun y => (y-v.im)/v.re)
    (by intro x; simp [hv']) (by intro y; dsimp only; rw [mul_div_cancel₀ _ hv',sub_add_cancel])
  have hh : Near A (r+r) H := hvi.comp (hb _ hu)
  have hs : Function.Surjective H := by
    intro y
    obtain ⟨x,hx⟩ := onto (hn u hu) u.im (v.re*y+v.im)
    dsimp only at hx
    exact ⟨x,by unfold H; rw [hx,add_sub_cancel_right,mul_div_cancel_left₀ _ hv']⟩
  let D (z : ℂ) := det (z-1) (u-v) / v.re
  refine ⟨S.image D,?_,ht D ?_⟩
  · intro t h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    apply Near.mono _ (show (r+(r+r))+((r+r)+r) ≤ 6*r by omega)
    apply shift ((hb z hz).comp hh) (hh.comp (hb z hz)) (hs.comp (onto (hn z hz) z.im))
    intro x
    simp only [H,Function.comp_apply,D,det,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    field_simp
    ring
  intro x _ y _ he
  have hu' : det (x-1) (u-v) = det (y-1) (u-v) :=
    (div_left_inj₀ hv').mp he
  rw [det_sub_left,det_sub_left] at hu'
  rw [det_sub_left,sub_eq_zero]
  linarith

theorem combine (hf : Near A r (fun x => q*x+b)) (hq : q≠0)
    (hu : Near A s (fun x => x+a)) (hv : Near A s (fun x => x+t)) :
    Near A (2*s+2*r) (fun x => x+(a+q*t)) := by
  apply Near.mono _ (show (s+(r+s))+r ≤ 2*s+2*r by omega)
  apply shift (hu.comp (hf.comp hv)) hf (onto hq b)
  intro x
  simp only [Function.comp_apply]
  ring

end Boundary

end Directions.Critical
