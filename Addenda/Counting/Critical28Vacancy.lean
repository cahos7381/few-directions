module

public import Addenda.Counting.Critical28Intrinsic

/-!
# Charging each reflected pair of occupied orbits to the uncovered positions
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

def mirrorSet (d : ℂ) (A : Finset ℂ) := A.image (d/·)
def cover (d : ℂ) (A : Finset ℂ) := A∪mirrorSet d A

theorem cover_size (hd : d≠0) (hu : UnitSet A) (hm : d∉A*A) :
    (cover d A).card=2*A.card := by
  have hn : Disjoint A (mirrorSet d A) := by
    refine disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact hm (mem_mul.mpr ⟨_,hz,y,hy,div_mul_cancel₀ _ (unit_ne (hu _ hy))⟩)
  rw [cover,card_union_of_disjoint hn,mirrorSet,card_image_of_injective _ (reflect_injective hd),
    two_mul]

theorem mirror_cover (d : ℂ) (A : Finset ℂ) (h : ℕ) :
    cover (d^h) (proj h A)=proj h (cover d A) := by
  simp only [cover,mirrorSet,proj,image_union,image_image,Function.comp_def,div_pow]

theorem orbit_extend (hn : 0<n) (hu : ‖x‖=1) (hs : h∣n)
    (hb : b∈proj h (layer n x)) : Phase.lift h {b}⊆layer n x := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := in_proj.mp hb
  have hh : 0<h := Nat.pos_of_dvd_of_pos hs hn
  have he := mem_singleton.mp ((mem_lift hh).mp hy)
  rw [mem_layer hn (unit_ne hu)] at hz ⊢
  obtain ⟨j,hj⟩ := hs
  rwa [hj,pow_mul,he,←pow_mul,←hj]

namespace Cavity

variable (s : Cavity T D d n h) (f : Solution A T)
include s f

theorem no_product : d∉A*A := by rw [f.labels];exact disjoint_left.mp s.gap s.member

theorem arena (hx : x∈A) : cover d A ⊆ layer n x := by
  have hn := unit_ne (f.unit _ hx)
  have hd := unit_ne s.norm
  have hp : T/T⊆roots n := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_div.mp hz
    rw [mem_roots s.pos,div_pow,(mem_layer s.pos hd).mp (s.sub hu),
      (mem_layer s.pos hd).mp (s.sub hv),div_self (pow_ne_zero _ hd)]
  have hm := f.into_layer s.pos hp hx
  have he : d∈layer n (x^2) := by
    rw [mem_layer s.pos (pow_ne_zero _ hn),pow_two]
    exact ((mem_layer s.pos hd).mp (s.sub (f.labels.subset (mul_mem_mul hx hx)))).symm
  exact union_subset hm (image_subset_iff.mpr fun _ hy => square_layer s.pos hn he _ (hm hy))

theorem leftover (hx : x∈A) :
    (layer n x \ cover d A).card+1=D.card := by
  have he := card_sdiff_add_card_eq_card (s.arena f hx)
  rw [card_layer s.pos (unit_ne (f.unit _ hx)),
    cover_size (unit_ne s.norm) f.unit (s.no_product f)] at he
  have := s.size
  have := f.width
  omega

theorem vacant (hb : b∈proj h A) (hc : c∈proj h A) (he : b*c=d^h) :
    2*((slice h A b).card+(slice h A c).card)+D.card≤2*h := by
  apply s.span.vacant s.hu (slice_unit f.unit _ _) (slice_unit f.unit _ _)
    (in_fibre hb) (in_fibre hc) ⟨_,s.member⟩
  · refine s.gap.mono_right ?_
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
    exact f.labels.subset (mul_mem_mul (slice_sub hu) (slice_sub hv))
  intro u hu v hv z hz
  rw [mul_pow,(in_slice.mp hu).2,(in_slice.mp hv).2,he,s.span.orbit _ hz _ s.member]

theorem charge (hx : x∈A) (hb : b∈proj h A) (hc : c∈proj h A) (he : b*c=d^h) :
    D.card≤2*(slice h (layer n x \ cover d A) b).card := by
  have hu := power_unit f.unit h _ hb
  have hm : b∈proj h (layer n x) := image_mono _ ((show A⊆cover d A from
    subset_union_left ..).trans (s.arena f hx)) hb
  have hp := orbit_extend s.pos (f.unit _ hx) s.divisor hm
  have ht : Phase.lift h {b} ⊆ slice h (layer n x \ cover d A) b ∪
      (slice h A b ∪ mirrorSet d (slice h A c)) := by
    intro y hy
    have hv := mem_singleton.mp ((mem_lift s.span.pos).mp hy)
    by_cases hw : y∈cover d A
    · apply mem_union_right
      rcases mem_union.mp hw with hw|hw
      · exact mem_union_left _ (in_slice.mpr ⟨hw,hv⟩)
      obtain ⟨v,hv',rfl⟩ := mem_image.mp hw
      rw [div_pow,div_eq_iff (pow_ne_zero _ (unit_ne (f.unit _ hv')))] at hv
      have hf := mul_left_cancel₀ (unit_ne hu) (hv.symm.trans he.symm)
      exact mem_union_right _ (mem_image.mpr ⟨v,in_slice.mpr ⟨hv',hf⟩,rfl⟩)
    exact mem_union_left _ (in_slice.mpr ⟨mem_sdiff.mpr ⟨hp hy,hw⟩,hv⟩)
  have hu' : UnitSet {b} := fun _ hy => by rwa [mem_singleton.mp hy]
  have hl := (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))
  rw [card_lift s.span.pos hu',card_singleton,one_mul,mirrorSet,
    card_image_of_injective _ (reflect_injective (unit_ne s.norm))] at hl
  have := s.vacant f hb hc he
  omega

end Cavity

end Critical

end Bands
end Directions
