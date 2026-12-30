module

public import Addenda.Counting.Critical28Terminals

/-!
# Inverse construction from an integer cut
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

variable {e i l : ℕ} {o f : Bool}

def join (h : ℕ) (S V : Finset ℂ) := Critical.assemble h S 1 V

structure Frame (h r e p : ℕ) (o : Bool) (S V : Finset ℂ) : Prop where
  steps : 0<r
  side : 2*e≤h
  outer : UnitSet S
  member : (1:ℂ)∈S
  card : S.card=2*r+1
  inner : Built V h o e p

namespace Frame

variable (s : Frame h r e p o S V)
include s

theorem pos : 0<h := by have := s.side;have := s.inner.pos;omega

theorem outer_eq : proj h (join h S V)=S :=
  assemble_proj s.pos s.outer s.member s.inner.nonempty s.inner.normed

theorem inner_eq : slice h (join h S V) 1=V := assemble_slice s.pos s.inner.normed

theorem volume : 2*(r*h+e)=(join h S V).card+1 := by
  rw [join,assemble_card s.pos s.outer s.member s.inner.normed,s.card,Nat.add_sub_cancel,
    mul_assoc,mul_add,s.inner.width,add_assoc]

theorem unit : UnitSet (join h S V) := assembled_units s.pos s.outer s.inner.unit

theorem one : (1:ℂ)∉join h S V := by
  rw [join,in_assemble s.pos,one_pow]
  simp [s.inner.absent]

theorem symmetry : RigidChoice (join h S V) := by
  intro a ha
  obtain ⟨x,hx⟩ := s.inner.nonempty
  have hsub (x : ℂ) (hx : x∈V) : x∈join h S V := (in_assemble s.pos).mpr (.inr hx)
  have hax := ha _ (hsub _ hx)
  have hn := left_ne_zero_of_mul (unit_ne (s.unit _ hax))
  have hm : a^h∈S := by
    rw [←s.outer_eq]
    exact in_proj.mpr ⟨_,hax,by rw [mul_pow,s.inner.normed _ hx,mul_one]⟩
  have he : a^h=1 := by
    by_contra hl
    have hv : a∈join h S V := (in_assemble s.pos).mpr (.inl ⟨hl,hm⟩)
    have hd : shift a (join h S V)=join h S V :=
      eq_of_subset_of_card_le (image_subset_iff.mpr ha) (by rw [shift_size hn])
    obtain ⟨x,hx,hf⟩ := mem_shift.mp (hd.symm.subset hv)
    exact s.one (by rwa [←mul_left_cancel₀ hn (hf.trans (mul_one a).symm)])
  apply s.inner.rigid
  intro y hy
  rw [←s.inner_eq]
  exact in_slice.mpr ⟨ha _ (hsub _ hy),by rw [mul_pow,he,s.inner.normed _ hy,mul_one]⟩

theorem node (hk : Whole (join h S V) h 1 ∨ ArcTest S 1) :
    Node (join h S V) h 1 := by
  have he := s.steps
  have hh := s.side
  have hw := s.inner.width
  have hp := s.inner.pos
  constructor
  · omega
  · rw [s.outer_eq,s.card];omega
  · rw [s.outer_eq,s.card];exact ⟨_,rfl⟩
  · rw [s.outer_eq];exact s.member
  · rw [s.inner_eq];exact ⟨e-1,by omega⟩
  · rw [s.inner_eq];omega
  · rw [s.outer_eq,s.inner_eq];rfl
  · rw [s.outer_eq];exact hk

theorem powered (hd : h∣n) (hf : ∀ z∈S, z^(n/h)=1) :
    ∀ x∈join h S V, x^n=1 := by
  intro x hx
  have hg : x^h∈S := s.outer_eq.subset (in_proj.mpr ⟨_,hx,rfl⟩)
  have := hf _ hg
  rwa [←pow_mul,Nat.mul_div_cancel' hd] at this

theorem missing : missingOrbit (join h S V) h 1=missingOrbit V h 1 := by
  ext x
  simp only [missingOrbit,mem_sdiff,mem_lift s.pos,mem_singleton,join,in_assemble s.pos]
  tauto

end Frame


end Critical

end Bands
end Directions
