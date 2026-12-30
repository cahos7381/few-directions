module

public import Addenda.Counting.Critical28Vacancy

/-!
# All critical square roots share a common low-expansion order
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

namespace Cavity

variable (s : Cavity T D d n h) (f : Solution A T)
include s f

theorem few_faces (hx : x∈A) :
    (proj h A ∩ mirrorSet (d^h) (proj h A)).card≤1 := by
  let W := layer n x \ cover d A
  have cost (b : ℂ) (hb : b∈proj h A ∩ mirrorSet (d^h) (proj h A)) :
      D.card≤2*(slice h W b).card := by
    obtain ⟨hb,ht⟩ := mem_inter.mp hb
    obtain ⟨v,hv,he⟩ := mem_image.mp ht
    exact s.charge f hx hb hv (by rw [←he,div_mul_cancel₀ _ (unit_ne (power_unit f.unit _ _ hv))])
  apply card_le_one.mpr
  intro b hb c hc
  by_contra hne
  have hd : Disjoint (slice h W b) (slice h W c) := by
    refine disjoint_left.mpr fun z hz hz' => hne ?_
    exact (in_slice.mp hz).2.symm.trans (in_slice.mp hz').2
  have ht := card_le_card (show slice h W b∪slice h W c⊆W from union_subset slice_sub slice_sub)
  rw [card_union_of_disjoint hd] at ht
  have hw : W.card+1=D.card := s.leftover f hx
  have := cost _ hb
  have := cost _ hc
  omega

theorem large_quotient (hx : x∈A) :
    2*(proj h A).card*h≤n+h := by
  let W := layer n x
  have hu : UnitSet W := fun _ hz => layer_unit s.pos (f.unit _ hx) hz
  have hw : (proj h W).card*h=n := by
    have he : fill W h=W := by
      refine Subset.antisymm ?_ (fill_sub s.span.pos _)
      intro z hz
      obtain ⟨y,hy,he⟩ := (in_fill s.span.pos).mp hz
      exact orbit_extend s.pos (f.unit _ hx) s.divisor (in_proj.mpr ⟨_,hy,rfl⟩)
        ((mem_lift s.span.pos).mpr (mem_singleton.mpr he.symm))
    rw [←show (fill W h).card=(proj h W).card*h from fill_card hu s.span.pos,he]
    exact card_layer s.pos (unit_ne (f.unit _ hx))
  have ht : cover (d^h) (proj h A) ⊆ proj h W := by
    rw [mirror_cover]
    exact image_mono _ (s.arena f hx)
  have hc := card_union_add_card_inter (proj h A) (mirrorSet (d^h) (proj h A))
  have hm : (mirrorSet (d^h) (proj h A)).card=(proj h A).card :=
    card_image_of_injective _ (reflect_injective (pow_ne_zero _ (unit_ne s.norm)))
  rw [hm] at hc
  have hb := s.few_faces f hx
  have hg := card_le_card ht
  unfold cover at hg
  have hl := Nat.mul_le_mul_right h (show 2*(proj h A).card≤(proj h W).card+1 by omega)
  rwa [Nat.succ_mul (proj h W).card,hw] at hl

theorem shared : Low A h := by
  have hn := s.large
  have hp := s.proper
  have hs := s.size
  have hf := f.width
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  have hu := s.large_quotient f hx
  rw [mul_assoc] at hu
  have hv := card_le_card (fill_sub s.span.pos A)
  rw [fill_card f.unit s.span.pos] at hv
  change A.card≤(proj h A).card*h at hv
  refine ⟨s.span.pos,?_,by omega⟩
  by_contra! he
  have hl := Nat.mul_le_mul_right h (show (proj h A).card≤1 by omega)
  rw [one_mul] at hl
  omega

theorem shared_split : ∃ b, Split A T h b ∧ proj h T=layer (proj h T).card (b^2) := by
  obtain ⟨b,hb⟩ := (s.shared f).sparse f.unit (by rw [f.labels];exact s.rigid)
    (s.span.many s.many)
  have g := hb.split f s.rigid
  obtain ⟨z,hz,he⟩ := hb.witness
  have hm : z∈D := by
    rw [s.holes,←s.full]
    rw [f.labels] at he
    refine mem_sdiff.mpr ⟨(mem_lift s.span.pos).mpr ?_,he⟩
    rw [hz]
    exact g.outer.labels.subset (mul_mem_mul hb.mem hb.mem)
  have ht : b^2=d^h := by rw [pow_two,←hz,s.span.orbit _ hm _ s.member]
  exact ⟨b,g,by rw [ht];exact s.support⟩

end Cavity

end Critical

end Bands
end Directions
