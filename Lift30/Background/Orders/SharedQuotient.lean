module

public import Directions.Conic.DuoBudget
public import Directions.Occupancy.Energy

/-!
# Two dense sides with a small restricted cross product
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open Third Energy
open scoped Pointwise

variable {G : Type*} [CommGroup G] [DecidableEq G] {U V H : Finset G} {d : G}
  {A B S : Finset ℂ} {z : ℕ}

theorem Parameters.overlap (p : Parameters S G) (ha : A ⊆ S) (hb : B ⊆ S)
    (hd : d ∈ (A.image p.point)/(A.image p.point)) :
    2*B.card ≤ r (B.image p.point) d + (crossCodes A B).card+2 := by
  let Z := (crossCodes A B).image p.dir
  let V := B.image p.point
  have hV : V.card = B.card := card_image_of_injOn (p.inj.mono (coe_subset.mpr hb))
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_div.mp hd
  have hs (a) (ha' : a ∈ A.image p.point) : translate a V ⊆ insert (a*a) Z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_translate_iff.mp hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    by_cases hn : x = y
    · subst y;exact mem_insert_self ..
    exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_cross.mpr ⟨x,hx,y,hy,hn,rfl⟩,
      p.prod x (ha hx) y (hb hy) hn⟩)
  have hsub : translate u V ∪ translate v V ⊆ insert (u*u) (insert (v*v) Z) :=
    union_subset ((hs u hu).trans (insert_subset_insert _ (subset_insert ..)))
      ((hs v hv).trans (subset_insert ..))
  have hc := (card_le_card hsub).trans (card_insert_le _ _)
  have hi := card_insert_le (v*v) Z
  have ht := card_inter_add_card_union (translate u V) (translate v V)
  rw [card_translate,card_translate,r_inter,hV] at ht
  have hz : Z.card ≤ (crossCodes A B).card := card_image_le
  change 2*B.card ≤ r V _ + _ + 2
  omega

def DenseShift (U V : Finset G) : Prop :=
  ∀ d ∈ U/U, V.card+6 ≤ 2*r V d

theorem DenseShift.quot (a : DenseShift U V) {x y : G} (hx : x ∈ U/U)
    (hy : y ∈ U/U) : x/y ∈ V/V := by
  have h₁ := a _ hx
  have h₂ := a _ hy
  have h : ((V ∩ translate x V) ∩ (V ∩ translate y V)).Nonempty := by
    apply card_pos.mp
    have hs := card_le_card (show (V ∩ translate x V) ∪ (V ∩ translate y V) ⊆ V from
      union_subset inter_subset_left inter_subset_left)
    have := card_union_add_card_inter (V ∩ translate x V) (V ∩ translate y V)
    unfold r at h₁ h₂
    omega
  obtain ⟨w,hw⟩ := h
  obtain ⟨a,ha,he⟩ := mem_translate_iff.mp (mem_inter.mp (mem_inter.mp hw).1).2
  obtain ⟨b,hb,hf⟩ := mem_translate_iff.mp (mem_inter.mp (mem_inter.mp hw).2).2
  have hh : x/y = b/a := (div_eq_div_iff_mul_eq_mul.mpr ((he.trans hf.symm).trans (mul_comm ..)))
  rw [hh]
  exact div_mem_div hb ha

theorem DenseShift.sub (a : DenseShift U V) : U/U ⊆ V/V := by
  intro d hd
  simpa using a.quot hd (show (1 : G) ∈ U/U from by
    obtain ⟨x,hx,_⟩ := mem_div.mp hd
    simpa using div_mem_div hx hx)

theorem DenseShift.group (a : DenseShift U V) (b : DenseShift V U) (hu : U.Nonempty) :
    IsFiniteSubgroup (U/U) := by
  obtain ⟨x,hx⟩ := hu
  have one : (1 : G) ∈ U/U := by simpa using div_mem_div hx hx
  have inv (y : G) (hy : y ∈ U/U) : y⁻¹ ∈ U/U := by
    rw [←one_div]
    exact b.sub (a.quot one hy)
  refine ⟨one,?_,fun {y} hy => inv y hy⟩
  intro v w hv hw
  simpa only [div_inv_eq_mul] using b.sub (a.quot hv (inv _ hw))

theorem DenseShift.small (a : DenseShift U V) (b : DenseShift V U)
    (hv : 6 ≤ V.card) : (U/U).card + 4 < 2*V.card := by
  have he := Subset.antisymm a.sub b.sub
  have h₁ := sum_le_sum (s := U/U) (fun d hd => a d hd)
  rw [he,sum_const,smul_eq_mul,←mul_sum,Energy.sum_r] at h₁
  rw [he]
  by_contra! ht
  have h₂ := Nat.mul_le_mul_right (V.card+6) ht
  nlinarith

structure Thin (A B : Finset ℂ) : Prop where
  left : 6 ≤ A.card
  right : 6 ≤ B.card
  cost : 2*(crossCodes A B).card + 10 ≤ 3*min A.card B.card

theorem Thin.swap (a : Thin A B) : Thin B A := by
  refine ⟨a.right,a.left,?_⟩
  rw [Duo.swap B A,min_comm];exact a.cost

theorem Parameters.dense (p : Parameters S G) (ha : A ⊆ S) (hb : B ⊆ S) (c : Thin A B) :
    DenseShift (A.image p.point) (B.image p.point) := by
  intro d hd
  have := p.overlap ha hb hd
  rw [card_image_of_injOn (p.inj.mono (coe_subset.mpr hb))]
  have := c.cost
  omega

theorem shift_in (hd : d ∈ U) : U ⊆ translate d (U/U) := by
  intro x hx
  exact mem_translate_iff.mpr ⟨_,div_mem_div hx hd,by rw [mul_comm,div_mul_cancel]⟩

theorem Parameters.no_open (p : Parameters S G) (ha : A ⊆ S) (hb : B ⊆ S)
    (c : Thin A B) : (codes A).card + 4 < 2*A.card := by
  let U := A.image p.point
  let V := B.image p.point
  have a := p.dense ha hb c
  have b := p.dense hb ha c.swap
  have he : U.card = A.card := card_image_of_injOn (p.inj.mono (coe_subset.mpr ha))
  have hu : U.Nonempty := card_pos.mp (by rw [he];have := c.left;omega)
  have hg := a.group b hu
  have hc : (U/U).card+4 < 2*U.card := by
    rw [Subset.antisymm a.sub b.sub]
    exact b.small a (by rw [he];exact c.left)
  obtain ⟨x,hx⟩ := hu
  have hm := card_le_card (mul_subset_mul (shift_in hx) (shift_in hx))
  rw [hg.mul_coset,card_translate] at hm
  have hl : (codes A).card ≤ (U/U).card := (p.self ha).trans hm
  omega

end Duo

end Directions
