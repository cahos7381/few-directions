module

public import Addenda.Counting.Critical28Node

/-!
# Every accepted cut works for the entire inverse problem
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

namespace Node

variable (s : Node T h z) (ht : UnitSet T) (hr : RigidChoice T)
include s

theorem pos : 0<h := by have := s.group;omega

theorem nonempty : (slice h T z).Nonempty := in_fibre s.key

include ht

theorem norm : ‖z‖=1 := power_unit ht h _ s.key

theorem count : T.card=((proj h T).card-1)*h+(slice h T z).card := by
  have he := assemble_card (Y:=proj h T) s.pos (power_unit ht _) s.key
    (show ∀ x∈slice h T z, x^h=z from fun _ hx => (in_slice.mp hx).2)
  rwa [s.join] at he

theorem drop : h<half T ∧ 3*(slice h T z).card+2≤T.card := by
  have he := s.count ht
  have hc := s.partial_size
  have hp := card_pos.mpr s.nonempty
  have hs := Nat.mul_le_mul_right h (show 2≤(proj h T).card-1 by have := s.wide;omega)
  unfold half
  omega

theorem absent : ∃ w, w^h=z ∧ w∉T := by
  have hu : UnitSet {z} := fun _ hx => by rw [mem_singleton.mp hx,s.norm ht]
  have hn : ¬(Phase.lift h {z} ⊆ slice h T z) := by
    intro h
    have := card_le_card h
    rw [card_lift s.pos hu,card_singleton,one_mul] at this
    exact s.partial_size.not_ge this
  obtain ⟨w,hw,he⟩ := not_subset.mp hn
  have hc := mem_singleton.mp ((mem_lift s.pos).mp hw)
  exact ⟨_,hc,fun ht => he (in_slice.mpr ⟨ht,hc⟩)⟩

theorem low_arc (hc : ArcTest (proj h T) z) (f : Solution A T) : Low A h := by
  have hp := s.count ht
  have he := s.partial_size
  have hv := card_pos.mpr s.nonempty
  have hw := f.width
  have hm := card_le_card (fill_sub s.pos A)
  rw [fill_card f.unit s.pos] at hm
  change A.card≤(proj h A).card*h at hm
  have hl : (proj h T).card<2*(proj h A).card := by
    by_contra! hn
    obtain ⟨r,hk⟩ := s.odd
    have hs := Nat.mul_le_mul_right h (show 2*(proj h A).card+1≤(proj h T).card by omega)
    rw [Nat.sub_mul] at hp
    rw [Nat.succ_mul, mul_assoc] at hs
    have hh := Nat.mul_le_mul_right h s.wide
    omega
  have hq : proj h A*proj h A=proj h T := by rw [←proj_sq,f.labels]
  have ht' : UnitSet (proj h A) := power_unit f.unit h
  have hk := phase_bound ht' (by rw [hq];exact hc.rigid (power_unit ht h) s.odd)
    (by rwa [hq])
  rw [hq] at hk
  have hk' := congrArg (·*h) hk
  rw [mul_assoc,add_mul,one_mul] at hk'
  rw [Nat.sub_mul] at hp
  have := s.wide
  have hh := Nat.mul_le_mul_right h s.wide
  exact ⟨s.pos,by omega,by omega⟩

include hr

theorem low_full (hc : Whole T h z) (f : Solution A T) : Low A h := by
  let D := missingOrbit T h z
  let n := h*(proj h T).card
  have hp := s.pos
  have hs : 0<(proj h T).card := by have := s.wide;omega
  have hn := Nat.mul_pos hp hs
  have hd : D.Nonempty := card_pos.mp (by have := hc.many;unfold D;omega)
  obtain ⟨d,hd⟩ := hd
  have key (x : ℂ) (hx : x∈D) : x^h=z :=
    mem_singleton.mp ((mem_lift hp).mp (mem_sdiff.mp hx).1)
  have hu : ‖d‖=1 := (pow_left_inj₀ (norm_nonneg d) zero_le_one hp.ne').mp
    (by rw [←norm_pow,key _ hd,s.norm ht,one_pow])
  have hi : Span D h := ⟨hp,fun u hx v hy => (key u hx).trans (key v hy).symm,
    fun j hj ho => by by_contra! e;exact hc.minimal j (mem_range.mpr e) hj ho⟩
  have hw (x : ℂ) : x∈layer n d ↔ x^h∈proj h T := by
    rw [mem_layer hn (unit_ne hu),
      pow_mul,pow_mul,key _ hd,←mem_layer hs (unit_ne (s.norm ht))]
    exact (congrArg (fun U : Finset ℂ => x^h∈U) hc.eqn.symm).to_iff
  have he : D=layer n d \ T := by
    ext x
    rw [mem_sdiff,hw]
    constructor
    · exact fun hx => ⟨by rw [key _ hx];exact s.key,(mem_sdiff.mp hx).2⟩
    rintro ⟨hx,hx'⟩
    refine mem_sdiff.mpr ⟨(mem_lift hp).mpr (mem_singleton.mpr ?_),hx'⟩
    by_contra h
    exact hx' (s.join.subset ((in_assemble hp).mpr (.inl ⟨h,hx⟩)))
  have hlarge : 3*h≤n := by unfold n;rw [mul_comm h];exact Nat.mul_le_mul_right _ s.wide
  exact Cavity.shared ⟨ht,hr,hu,dvd_mul_right _ _,hlarge,hi,hc.many,hd,
    fun x hx => (hw _).mpr (in_proj.mpr ⟨_,hx,rfl⟩),he⟩ f

theorem uniform (f : Solution A T) : Low A h :=
  s.kind.elim (fun h => s.low_full ht hr h f) (fun h => s.low_arc ht h f)

theorem root (f : Solution A T) : ∃ b, Split A T h b ∧ z=b*b := by
  have hl := s.uniform ht hr f
  obtain ⟨b,hb⟩ := hl.sparse f.unit (by rw [f.labels];exact hr) s.group
  obtain ⟨w,hw,hn⟩ := s.absent ht
  refine ⟨_,hb.split f hr,?_⟩
  by_contra h
  exact hn (f.labels.subset (hb.outer f.unit (by rw [f.labels,hw];exact s.key) (by rwa [hw])))

end Node

end Critical

end Bands
end Directions
