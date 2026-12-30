module

public import Lift30.Background.Rigidity.PrismProject

/-!
# Longest possible consecutive block for a fixed normalized missing pair
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

theorem primitive_step (hg : IsPrimitiveRoot g (2*r*d)) (hr : 0<r) (hd : 0<d) :
    IsPrimitiveRoot (g^d) (2*r) := hg.pow (by positivity) (mul_comm ..)

theorem opposite_choice (f : Pair S r d δ) : Pair (S.image Neg.neg) r d δ := by
  have hs : S.image Neg.neg⊆roots (2*r*d) :=
    image_subset_iff.mpr fun _ hx => f.border.partner (f.sub hx)
  refine ⟨⟨hs,by rw [card_image_of_injective _ neg_injective,f.size],
    mem_image.mpr ⟨_,f.anti,neg_neg _⟩,f.second,f.ne,?_⟩,f.width,f.depth,f.odd,f.step⟩
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [neg_mul_neg] at he
  exact congrArg Neg.neg (f.forbid _ hu _ hv he)

def cap (r d : ℕ) := if r=1 then (d+1)/2 else r+1

namespace Pair
variable (f : Pair S r d δ)
include f

theorem closed_core (hz : (z^d)^2=1) (hm : z∈S) : -z∈S := by
  obtain ⟨y,hy,he⟩ := mem_image.mp ((f.core (opposite_choice f) hz).mp hm)
  rwa [←he,neg_neg]

theorem projected (hg : IsPrimitiveRoot g (2*r*d)) (hx : x≠0)
    (ht : shift x (arc g t)⊆S) (hr : 1<r) : t≤r+1 := by
  by_contra! h
  have hs : shift (x^d) (arc (g^d) (r+2))⊆shadow S d := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_shift.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hw
    have hu := ht (mem_shift.mpr ⟨_,mem_arc.mpr ⟨i,by omega,rfl⟩,rfl⟩)
    exact mem_image.mpr ⟨_,hu,by simp only [mul_pow,←pow_mul,mul_comm i d]⟩
  have := card_le_card hs
  rw [shift_size (pow_ne_zero _ hx),size_arc (primitive_step hg f.width f.pos)
    (by omega),f.shadow_size] at this
  omega

theorem double (hg : IsPrimitiveRoot g (2*r*d)) (hx : x≠0)
    (ht : shift x (arc g t)⊆S) (hr : r=1) : t≤(d+1)/2 := by
  subst r
  have hd := f.depth
  let k := min t d
  have hle : k≤d := min_le_right ..
  have hh : IsPrimitiveRoot g (2*d) := by simpa using hg
  have hs : shift x (pairedArc g k)⊆S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_shift.mp hz
    obtain ⟨i,hi,he⟩ := mem_paired.mp hy
    have hu : x*g^i∈S := ht (mem_shift.mpr
      ⟨_,mem_arc.mpr ⟨i,hi.trans_le (min_le_left ..),rfl⟩,rfl⟩)
    rcases he with rfl|rfl
    · exact hu
    rw [mul_neg]
    apply f.closed_core _ hu
    have hv := (mem_roots f.hp).mp (f.sub hu)
    rw [←pow_mul,mul_comm d]
    simpa using hv
  have hl := card_le_card hs
  rw [shift_size hx,Turn.paired_size hh hle,f.size_exact,one_mul] at hl
  unfold k at hl
  omega

theorem bound (hg : IsPrimitiveRoot g (2*r*d)) (hx : x≠0)
    (ht : shift x (arc g t)⊆S) : t≤cap r d := by
  unfold cap
  split
  · exact f.double hg hx ht ‹_›
  exact f.projected hg hx ht (by have := f.width;omega)

end Pair

end Turn.Rim

end Directions
