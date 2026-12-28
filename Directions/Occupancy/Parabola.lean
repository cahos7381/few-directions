module

public import Directions.Occupancy.Exceptions
public import Directions.Occupancy.Fan

/-!
# The first grid on a parabola

With t=(x,x²) on the parabola, choose as the first coordinate the slope
from another parabola point and as the second coordinate the slope from p.
This gives a quadratic-over-linear function of the first coordinate.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Grid

def Par (t : ℂ) : Prop := t.im = t.re ^ 2

variable {A B P : Finset ℂ} {t u p q : ℂ} {C : ℕ}

theorem Par.eq (ht : Par t) (hu : Par u) (he : t.re = u.re) : t = u :=
  Complex.ext he (ht.trans ((congrArg (· ^ 2) he).trans hu.symm))

theorem Par.re_ne (ht : Par t) (hu : Par u) (hne : t ≠ u) : t.re ≠ u.re :=
  fun he => hne (ht.eq hu he)

theorem Par.slope (ht : Par t) (hu : Par u) (hne : t ≠ u) :
    chart (code (t - u)) = t.re + u.re := by
  have hx := sub_ne_zero.mpr (ht.re_ne hu hne)
  rw [chart_slope (show (t - u).re ≠ 0 from hx), sub_im, sub_re, div_eq_iff hx, ht, hu]
  ring

def paraGraph (u p : ℂ) : Parabolic :=
  ⟨-2 * u.re, u.re ^ 2 - p.im, u.re + p.re⟩

theorem para_good (u : ℂ) (hp : ¬Par p) : (paraGraph u p).Good := by
  intro he
  apply hp
  unfold Par
  unfold paraGraph at he
  dsimp at he
  linear_combination -he

theorem para_same (ht : Par t) (hu : Par u) (he : paraGraph t p = paraGraph u q) :
    (u, q) = (t, p) := by
  have ha := congrArg Parabolic.a he
  have hb := congrArg Parabolic.b he
  have hc := congrArg Parabolic.c he
  simp only [paraGraph] at ha hb hc
  have htu := hu.eq ht (by linarith)
  subst u
  exact Prod.ext rfl (Complex.ext (by linarith) (by linarith))

theorem para_sample (ht : Par t) (u : ℂ) (hp : t.re ≠ p.re) :
    (paraGraph u p).At (t.re + u.re, chart (code (t - p))) := by
  have hn := sub_ne_zero.mpr hp
  rw [chart_slope (show (t - p).re ≠ 0 from hn), sub_re, sub_im, ht]
  constructor
  · simp only [paraGraph, add_comm t.re, add_sub_add_left_eq_sub]
    exact hn
  · simp only [paraGraph, add_comm t.re, add_sub_add_left_eq_sub, div_mul_cancel₀ _ hn]
    ring

theorem para_hits (hs : A ⊆ P) (ha : ∀ x ∈ A, Par x) (hu : u ∈ A)
    (hp : p ∈ P) (he : ¬Par p) :
    Hits (paraGraph u p).At ((codes P).image chart) ((codes P).image chart) (A.card - 3) := by
  have hinj : Set.InjOn Complex.re ↑(A.erase u) :=
    fun _ ht _ hw => (ha _ (mem_erase.mp ht).2).eq (ha _ (mem_erase.mp hw).2)
  obtain ⟨D, hd, hc, hn⟩ := avoid_value hinj p.re
  have ht : D ⊆ A := hd.trans (erase_subset ..)
  apply hits_of_injection (D := D) (f := fun t => (t.re + u.re, chart (code (t - p))))
    (by rw [card_erase_of_mem hu] at hc; omega)
  · intro t h
    have hne := (mem_erase.mp (hd h)).1
    have htp : t ≠ p := fun e => he (e ▸ ha _ (ht h))
    refine mem_product.mpr ⟨?_, mem_image_of_mem _ (code_sub_mem (hs (ht h)) hp htp)⟩
    exact mem_image.mpr ⟨_, code_sub_mem (hs (ht h)) (hs hu) hne,
      (ha _ (ht h)).slope (ha _ hu) hne⟩
  · exact fun _ h => para_sample (ha _ (ht h)) u (hn _ h)
  · intro x hx y hy hxy
    exact hinj (hd hx) (hd hy) (add_right_cancel (show x.re + u.re = y.re + u.re from
      congrArg Prod.fst hxy))

theorem parabola_exception_bound (hc : 0 < C)
    (hs : A ⊆ P) (hb : B ⊆ P) (hu : ∀ t ∈ A, Par t) (he : ∀ p ∈ B, ¬Par p)
    (ha : 512 ≤ A.card) (hn : P.card ≤ C * A.card)
    (hm : (codes P).card ≤ 2 * P.card) : B.card ≤ exceptionBound C := by
  let F (x : ℂ × ℂ) := paraGraph x.1 x.2
  let I := (A ×ˢ B).image F
  have hi : A.card * B.card ≤ 2 * I.card := by
    rw [← card_product]
    apply at_most_two id
    intro x hx y hy hf
    exact Or.inl (para_same (hu _ (mem_product.mp hx).1) (hu _ (mem_product.mp hy).1) hf)
  have good : ∀ f ∈ I, f.Good := by
    intro f hf
    obtain ⟨⟨u, p⟩, hx, rfl⟩ := mem_image.mp hf
    exact para_good _ (he _ (mem_product.mp hx).2)
  refine exceptions (R := Parabolic.At) hc ha hn hm
    (X := (codes P).image chart) (Y := (codes P).image chart) card_image_le card_image_le hi ?_
    (fun f _ => f.orderable) (Parabolic.rigid good)
  intro f hf
  obtain ⟨⟨u, p⟩, hx, rfl⟩ := mem_image.mp hf
  obtain ⟨hu', hp⟩ := mem_product.mp hx
  exact para_hits hs hu hu' (hb hp) (he _ hp)

end Directions
