module

public import Addenda.Counting.SpectrumFrame

/-!
# Least squares in affine coordinates and their orthogonal complement
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spectrum

open scoped Classical
open Gauge Scale
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
variable {f g : ℂ → ℂ} {w : ι → ℂ}

theorem orth_linear (hs : ∑ i∈S, w i = 0) (a b c : ℂ) :
    gram S w (linear x y a b c) =
      conj a*gram S w x + conj b*gram S w y := by
  have he : gram S w (linear x y a b c) =
      conj a*gram S w x + conj b*gram S w y + conj c*(∑ i∈S, w i) := by
    simp only [gram,linear,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [map_add,map_add,map_mul,map_mul]
    ring
  rw [he,hs,mul_zero,add_zero]

theorem frame.restore (h : frame S x y u v)
    (hs : ∑ i∈S, w i = 0) (hu : gram S w u = 0) (hv : gram S w v = 0) :
    gram S w x = 0 ∧ gram S w y = 0 := by
  obtain ⟨_,p,q,t,hp,hq,h₁,h₂⟩ := h
  have eu : u = linear x y p 0 (-p*mean S x) := by
    ext1 i
    rw [h₁]
    unfold linear centered
    ring
  have ev : v = linear x y (-q*t) q (q*(t*mean S x - mean S y)) := by
    ext1 i
    rw [h₂]
    unfold linear Gauge.residual centered
    ring
  rw [eu,orth_linear hs,map_zero,zero_mul,add_zero] at hu
  have hx := (mul_eq_zero.mp hu).resolve_left (by simpa using hp)
  rw [ev,orth_linear hs,hx,mul_zero,zero_add] at hv
  exact ⟨hx,(mul_eq_zero.mp hv).resolve_left (by simpa using hq)⟩

theorem nearest (hf : frame S x y u v) (hs : S.Nonempty)
    (he : tail S u v z = off x y z a b c) (p q r : ℂ) :
    power S (off x y z a b c) ≤ power S (off x y z p q r) := by
  obtain ⟨hz,hu,hv⟩ := residual_zero hf.1 hs z
  obtain ⟨hx,hy⟩ := hf.restore hz hu hv
  let f := linear x y (a-p) (b-q) (c-r)
  have ho : gram S (tail S u v z) f = 0 := by
    unfold f
    rw [orth_linear hz,hx,hy,mul_zero,mul_zero,add_zero]
  have hq : off x y z p q r = fun i => 1*tail S u v z i + f i := by
    ext1 i
    rw [he]
    unfold f off linear
    ring
  rw [hq,power_ortho ho,map_one,one_mul,he]
  exact le_add_of_nonneg_right (power_nonneg ..)

end Spectrum

end Directions
