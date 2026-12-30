module

public import Addenda.Counting.Critical28Holes

/-!
# An intrinsic layer size from the missing products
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

/-- All missing products lie in a proper suborbit. The size of its
difference group is intrinsic to the support. -/
structure Cavity (T D : Finset ℂ) (d : ℂ) (n h : ℕ) : Prop where
  unit : UnitSet T
  rigid : RigidChoice T
  norm : ‖d‖=1
  divisor : h∣n
  large : 3*h≤n
  span : Span D h
  many : 2≤D.card
  member : d∈D
  sub : T⊆layer n d
  holes : D=layer n d \ T

theorem sub_layer (hn : 0<n) (hd : d≠0) (he : h∣n) (hh : 0<h) :
    layer h d⊆layer n d := by
  intro z hz
  rw [mem_layer hn hd]
  obtain ⟨q,rfl⟩ := he
  rw [pow_mul,pow_mul,(mem_layer hh hd).mp hz]

namespace Cavity

variable (s : Cavity T D d n h)
include s

theorem pos : 0<n := by have := s.large;have := s.span.pos;omega

theorem hu : UnitSet D := fun _ hx =>
  layer_unit s.pos s.norm (mem_sdiff.mp (s.holes.subset hx)).1

theorem gap : Disjoint D T :=
  disjoint_left.mpr fun _ hx => (mem_sdiff.mp (s.holes.subset hx)).2

theorem hole_sub : D⊆layer h d :=
  fun _ hx => (mem_layer s.span.pos (unit_ne s.norm)).mpr (s.span.orbit _ hx _ s.member)

theorem size : D.card+T.card=n := by
  rw [s.holes,card_sdiff_add_card_eq_card s.sub,card_layer s.pos (unit_ne s.norm)]

theorem proper : D.card<h := by
  by_contra! hle
  have he := eq_of_subset_of_card_le s.hole_sub
    (by rw [card_layer s.span.pos (unit_ne s.norm)];exact hle)
  have hp := s.span.pos
  have hm : roots h⊆{1} := by
    intro c hc
    apply mem_singleton.mpr
    apply s.rigid
    intro x hx
    have hc' := (mem_roots hp).mp hc
    have hy : c*x∈layer n d := by
      have hn : c^n=1 := by
        obtain ⟨q,hq⟩ := s.divisor
        rw [hq,pow_mul,hc',one_pow]
      rw [mem_layer s.pos (unit_ne s.norm),mul_pow,hn,one_mul]
      exact (mem_layer s.pos (unit_ne s.norm)).mp (s.sub hx)
    by_contra ht
    have hz : c*x∈D := s.holes.symm.subset (mem_sdiff.mpr ⟨hy,ht⟩)
    have hw := (mem_layer hp (unit_ne s.norm)).mp (he.subset hz)
    rw [mul_pow,hc',one_mul] at hw
    exact disjoint_left.mp s.gap (he.symm.subset
      ((mem_layer hp (unit_ne s.norm)).mpr hw)) hx
  have := card_le_card hm
  rw [card_roots hp,card_singleton] at this
  have := s.span.many s.many
  omega

theorem point : ∃ z∈T, z^h=d^h := by
  have hn : ¬layer h d ⊆ D := by
    intro h
    have := card_le_card h
    rw [card_layer s.span.pos (unit_ne s.norm)] at this
    exact s.proper.not_ge this
  obtain ⟨x,hx,he⟩ := not_subset.mp hn
  have hs := sub_layer s.pos (unit_ne s.norm) s.divisor s.span.pos hx
  refine ⟨x,?_,(mem_layer s.span.pos (unit_ne s.norm)).mp hx⟩
  by_contra ht
  exact he (s.holes.symm.subset (mem_sdiff.mpr ⟨hs,ht⟩))

theorem full : fill T h=layer n d := by
  ext z
  rw [in_fill s.span.pos]
  constructor
  · rintro ⟨x,hx,he⟩
    have hh := (mem_layer s.pos (unit_ne s.norm)).mp (s.sub hx)
    rw [mem_layer s.pos (unit_ne s.norm)]
    obtain ⟨q,hq⟩ := s.divisor
    rwa [hq,pow_mul,←he,←pow_mul,←hq]
  intro hz
  by_cases ht : z∈T
  · exact ⟨z,ht,rfl⟩
  obtain ⟨x,hx,he⟩ := s.point
  exact ⟨x,hx,he.trans (s.span.orbit _ s.member _
    (s.holes.symm.subset (mem_sdiff.mpr ⟨hz,ht⟩)))⟩

theorem projected_card : (proj h T).card*h=n := by
  change (T.image (·^h)).card*h=n
  rw [←fill_card s.unit s.span.pos,s.full,card_layer s.pos (unit_ne s.norm)]

theorem support : proj h T=layer (proj h T).card (d^h) := by
  have hh := s.span.pos
  have hp : 0<(proj h T).card := Nat.pos_of_mul_pos_right (s.projected_card.symm ▸ s.pos)
  have hn := pow_ne_zero h (unit_ne s.norm)
  refine eq_of_subset_of_card_le ?_ (by rw [card_layer hp hn])
  intro z hz
  obtain ⟨x,hx,rfl⟩ := in_proj.mp hz
  rw [mem_layer hp hn,←pow_mul,←pow_mul,mul_comm h,s.projected_card]
  exact (mem_layer s.pos (unit_ne s.norm)).mp (s.sub hx)

end Cavity

end Critical

end Bands
end Directions
