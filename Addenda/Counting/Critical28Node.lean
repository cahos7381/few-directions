module

public import Addenda.Counting.Critical28Test

/-!
# Testing a cut of the support without knowing a square root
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

def missingOrbit (T : Finset ℂ) (h : ℕ) (z : ℂ) := Phase.lift h {z} \ T

/-- Test for a full quotient. Only orbit orders less than h need be
checked in the final condition. -/
structure Whole (T : Finset ℂ) (h : ℕ) (z : ℂ) : Prop where
  eqn : proj h T=layer (proj h T).card z
  many : 2≤(missingOrbit T h z).card
  minimal : ∀ j∈range h, 0<j → ¬InOrbit (missingOrbit T h z) j

structure Node (T : Finset ℂ) (h : ℕ) (z : ℂ) : Prop where
  group : 2≤h
  wide : 3≤(proj h T).card
  odd : Odd (proj h T).card
  key : z∈proj h T
  odd_slice : Odd (slice h T z).card
  partial_size : (slice h T z).card<h
  join : Critical.assemble h (proj h T) z (slice h T z)=T
  kind : Whole T h z ∨ ArcTest (proj h T) z

theorem Split.node (s : Split A T h b) (f : Solution A T) (hh : 2≤h)
    (hc : Whole T h (b*b) ∨ ArcTest (proj h T) (b*b)) : Node T h (b*b) := by
  have hv := s.low.many
  have hw := s.outer.width
  have hs := s.small
  have ht := s.inner.width
  exact ⟨hh,by omega,s.outer.odd,s.outer.labels.subset (mul_mem_mul s.alone.1 s.alone.1),
    s.inner.odd,by omega,s.assembled_target f,hc⟩

theorem Cavity.node (s : Cavity T D d n h) (f : Solution A T) : Node T h (d^h) := by
  obtain ⟨b,t,-⟩ := s.shared_split f
  have hp := s.span.pos
  have hf : D=missingOrbit T h (d^h) := by
    ext z
    rw [missingOrbit,mem_sdiff,mem_lift hp,mem_singleton]
    constructor
    · intro hz
      exact ⟨s.span.orbit _ hz _ s.member,disjoint_left.mp s.gap hz⟩
    rintro ⟨hz,hn⟩
    exact s.holes.symm.subset (mem_sdiff.mpr
      ⟨sub_layer s.pos (unit_ne s.norm) s.divisor hp
        ((mem_layer hp (unit_ne s.norm)).mpr hz),hn⟩)
  have hg : Whole T h (d^h) := ⟨s.support,by rw [←hf];exact s.many,by
    rw [←hf];exact fun j hj hj' ho => (mem_range.mp hj).not_ge (s.span.least j hj' ho)⟩
  obtain ⟨z,hz,hn⟩ := (t.sparse f s.rigid (s.span.many s.many)).witness
  have hm : z∈D := by
    rw [s.holes,←s.full]
    rw [f.labels] at hn
    exact mem_sdiff.mpr ⟨(mem_lift hp).mpr (by rw [hz];exact t.outer.labels.subset (mul_mem_mul t.alone.1 t.alone.1)),hn⟩
  have hb : d^h=b*b := (s.span.orbit _ s.member _ hm).trans hz
  rw [hb] at hg ⊢
  exact t.node f (s.span.many s.many) (.inl hg)

theorem detect (f : Solution A T) (hr : RigidChoice T) (hk : 2≤A.card)
    (hn : ¬Punctured T A.card) (hl : ¬LongTest T A.card) :
    ∃ h z, Node T h z := by
  rcases canonical f hr hk hn with g|⟨h,hh,b,s,-,hc⟩
  · exact (hl (g.test f hk)).elim
  by_cases he : proj h T=layer (proj h T).card (b^2)
  · obtain ⟨D,d,n,j,hj⟩ := s.cavity f hr hh hn he
    exact ⟨_,_,hj.node f⟩
  have hq := reduced_run s.outer s.alone (hc.resolve_left he) he
  exact ⟨_,_,s.node f hh (.inr (ArcTest.of_run s.outer s.alone s.low.many hq))⟩

end Critical

end Bands
end Directions
