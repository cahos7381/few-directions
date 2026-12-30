module

public import Addenda.Counting.Critical28Cosets

/-!
# A missing product singles out one exceptional orbit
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

/-- Low expansion after adjoining the h-th roots of unity. -/
structure Low (A : Finset ℂ) (h : ℕ) : Prop where
  pos : 0<h
  many : 2≤(proj h A).card
  cost : (proj h A).card*h<A.card+h

def Alone (A : Finset ℂ) (b : ℂ) : Prop :=
  b∈A ∧ ∀ u∈A, ∀ v∈A, u*v=b*b → u=b

structure Sparse (A : Finset ℂ) (h : ℕ) (b : ℂ) : Prop extends Low A h where
  mem : b∈proj h A
  small : 2*(slice h A b).card≤h
  witness : ∃ z, z^h=b*b ∧ z∉A*A

theorem Low.missing (f : Low A h) (hr : RigidChoice (A*A))
    (hh : 2≤h) : ∃ z∈fill (A*A) h, z∉A*A := by
  apply not_subset.mp
  intro he
  have ht : roots h⊆{1} := by
    intro w hw
    apply mem_singleton.mpr
    apply hr
    intro x hx
    exact he ((in_fill f.pos).mpr ⟨x,hx,by
      rw [mul_pow,(mem_roots f.pos).mp hw,one_mul]⟩)
  have := card_le_card ht
  rw [card_roots f.pos,card_singleton] at this
  omega

theorem Low.only (f : Low A h) (hu : UnitSet A)
    (hz : z∉A*A) (hb : b∈proj h A) (hc : c∈proj h A) (he : z^h=b*c) :
    b=c ∧ 2*(slice h A b).card≤h := by
  have hs : (slice h A b).card+(slice h A c).card≤h := by
    by_contra! h
    exact hz (full_slice f.pos hb hc hu h ((mem_lift f.pos).mpr (mem_singleton.mpr he)))
  have h : b=c := by_contra fun hn => (two_parts f.pos hb hc hn hu f.cost).not_ge hs
  rw [←h] at hs
  exact ⟨h,by omega⟩

theorem Low.sparse (f : Low A h) (hu : UnitSet A) (hr : RigidChoice (A*A))
    (hh : 2≤h) : ∃ b, Sparse A h b := by
  obtain ⟨z,hz,hn⟩ := f.missing hr hh
  have hv : z^h∈proj h (A*A) := (mem_lift f.pos).mp hz
  rw [proj_sq] at hv
  obtain ⟨b,hb,c,hc,he⟩ := mem_mul.mp hv
  obtain ⟨rfl,hl⟩ := f.only hu hn hb hc he.symm
  exact ⟨_,f,hb,hl,z,he.symm,hn⟩

namespace Sparse

variable (s : Sparse A h b) (hu : UnitSet A)
include s hu

theorem single (hc : c∈proj h A) (hl : 2*(slice h A c).card≤h) : c=b := by
  by_contra hn
  have := two_parts s.pos hc s.mem hn hu s.cost
  have := s.small
  omega

theorem alone : Alone (proj h A) b := by
  obtain ⟨z,hz,hn⟩ := s.witness
  refine ⟨s.mem,fun u h₁ v h₂ he => s.single hu h₁ ?_⟩
  exact (s.only hu hn h₁ h₂ (hz.trans he.symm)).2

theorem inner : slice h (A*A) (b*b)=slice h A b*slice h A b := by
  ext z
  rw [in_slice,mem_mul,mem_mul]
  constructor
  · rintro ⟨⟨u,h₁,v,h₂,rfl⟩,he⟩
    rw [mul_pow] at he
    have hz := (s.alone hu).2
    have h₁' : u^h∈proj h A := in_proj.mpr ⟨_,h₁,rfl⟩
    have h₂' : v^h∈proj h A := in_proj.mpr ⟨_,h₂,rfl⟩
    exact ⟨_,in_slice.mpr ⟨h₁,hz _ h₁' _ h₂' he⟩,
      _,in_slice.mpr ⟨h₂,hz _ h₂' _ h₁' ((mul_comm ..).trans he)⟩,rfl⟩
  rintro ⟨u,h₁,v,h₂,rfl⟩
  exact ⟨⟨_,slice_sub h₁,_,slice_sub h₂,rfl⟩,by rw [mul_pow,(in_slice.mp h₁).2,(in_slice.mp h₂).2]⟩

theorem outer (ht : z^h∈proj h (A*A)) (hn : z^h≠b*b) : z∈A*A := by
  by_contra hz
  rw [proj_sq] at ht
  obtain ⟨u,hu',v,hv',he⟩ := mem_mul.mp ht
  obtain ⟨rfl,hs⟩ := s.only hu hz hu' hv' he.symm
  have hv := s.single hu hu' hs
  exact hn (he.symm.trans (by rw [hv]))

theorem products : A*A = Phase.lift h ((proj h (A*A)).erase (b*b)) ∪
    slice h (A*A) (b*b) := by
  refine Subset.antisymm (split_sub s.pos _ _) (union_subset ?_ slice_sub)
  intro z hz
  obtain ⟨hn,ht⟩ := mem_erase.mp ((mem_lift s.pos).mp hz)
  exact s.outer hu ht hn

end Sparse

end Critical

end Bands
end Directions
