module

public import Addenda.Asymptotics.BadTip

/-!
# A blocked contact produces a weighted identity on three or fewer vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

open Chord

def blocked (h : ℕ) (p : ℂ) := (roots h).filter fun x => ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ ≠ 1 ∧
  code u = p ∧ Touch u x ∧ ∃ y ∈ roots h, ∃ z ∈ roots h, y ≠ z ∧ Through u y z

theorem repeated (hu : u ≠ 0) (ht : Touch u x) (hs : Through u y z) :
    vertexSum x x (-y) (-z) (code u) = 0 := by
  unfold Touch at ht
  unfold Through at hs
  unfold vertexSum
  linear_combination -(code u + y*z)*ht + (code u + x^2)*hs +
    (x^2-y*z)*(reflect_mul hu one_ne_zero).2

theorem not_diameter (hh : 0 < h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (hy : y ∈ roots h) (hs : Through u y z) : y+z ≠ 0 := by
  intro he
  have ht : code u = y*y := by
    rw [code,div_eq_iff (by simpa using hu)]
    have hz := eq_neg_of_add_eq_zero_right he
    rw [hz] at hs
    unfold Through at hs
    linear_combination hs
  exact hp (ht.symm ▸ mul_mem_roots hh hy hy)

theorem tangent_diff (hu : ‖u‖ ≠ 1) (hx : ‖x‖ = 1) (ht : Touch u x)
    (hn : y ≠ z) (hs : Through u y z) : x+ -y ≠ 0 := by
  rw [←sub_eq_add_neg,sub_ne_zero]
  rintro rfl
  exact hn (through_unique hu hx ht hs)

theorem power {F : Frame} (g : Ref h K p Y v) (hf : F.charts Y v) (hv : Even h) (hp : p ∉ roots h)
    (hx : x ∈ blocked h p) (hk : covers k (6*Y.card)) :
    (x/F.origin)^(2*k) ∈ F.cube 5 k := by
  obtain ⟨hxr,u,hu,ho,rfl,ht,y,hy,z,hz,hn,hs⟩ := mem_filter.mp hx
  have h₁ := roots_unit g.pos hxr
  exact square g hf hv hp (code_norm hu) hxr (Moving.neg_root g.pos hv hy) (Moving.neg_root g.pos hv hz)
    (tangent_diff ho h₁ ht hn hs) (tangent_diff ho h₁ ht hn.symm hs.swap)
    (by rw [←neg_add,neg_ne_zero];exact not_diameter g.pos hu hp hy hs) (repeated hu ht hs) hk

end Tangencies

end Trace

end Directions
