module

public import Lift30.Background.Orders.RayField

/-!
# Antipodal observer pairs and roots of odd order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ray

open scoped Classical
open Wiring Corners Jet
variable {P A B U O : Finset ℂ} {a b c d p q x y : ℂ} {F : PlaneMap}
  {h m n v o r s k j L M W : ℕ}

open Duo Chord LinearBound

theorem arc (ha : A ⊆ roots h) (hh : 0 < h) : Arc A h := by
  refine ⟨hh,1,norm_one,?_⟩
  exact fun x hx => mem_image.mpr ⟨x,ha hx,one_mul x⟩

theorem odd_dark (hg : General P) (hs : A ⊆ P) (hh : 0 < h) (ha : A ⊆ roots h)
    (ho : Odd h) (hp : p ∈ poles P) :
    A.card - 4 ≤ (outside h A p).card := by
  have he : Arc (layer h (-1)) h := ⟨hh,-1,by simp,Subset.refl _⟩
  have hd := (arc ha hh).odd_old he ho (pole hp).2.1 (pole hp).2.2
  have ht := card_sdiff_add_card_inter (A.image (fan p)) (layer h (-1))
  rw [card_image_of_injOn (hg.fan_injective (pole hp).1 hs (avoids ha hh hp))] at ht
  unfold outside
  omega

theorem anti_meet (hh : 0 < h) (ha : A ⊆ roots h) (ho : Odd h) (hp : p ∈ poles P) :
    (A.image (fan p) ∩ A.image (fan (-p))).card ≤ 4 := by
  have hA := arc ha hh
  have hB : Arc (layer h (-1)) h := ⟨hh,-1,by simp,Subset.refl _⟩
  let B := A.filter (fun x => partner p x ∈ layer h (-1))
  have hs : A.image (fan p) ∩ A.image (fan (-p)) ⊆ B.image (fan p) := by
    intro d hd
    obtain ⟨hl,hr⟩ := mem_inter.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨y,hy,e⟩ := mem_image.mp hr
    have hn : x ≠ -y := by
      intro he
      have hz := (mem_roots hh).mp (ha hx)
      rw [he,ho.neg_pow,(mem_roots hh).mp (ha hy)] at hz
      norm_num at hz
    have he : fan p x = fan p (-y) := by
      rw [←e, fan, fan,show -y-p = -(y- -p) by ring,code_neg]
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hx,?_⟩)
    rw [past_partner (hA.unit hx) (by rw [norm_neg,hA.unit hy]) (pole hp).2.2 hn he]
    exact mem_image.mpr ⟨y,ha hy,neg_one_mul y⟩
  exact ((card_le_card hs).trans card_image_le).trans
    (hA.odd_pencil hB ho (pole hp).2.1 (pole hp).2.2)

theorem odd_meet (ha : A ⊆ roots h) (hh : 0 < h) (ho : Odd h) (hp : p ∈ poles P)
    (hq : q ∈ poles P) (hd : p ≠ q) :
    (outside h A p ∩ outside h A q).card ≤ 12 := by
  by_cases he : p^2 = q^2
  · have e : q = -p := (sq_eq_sq_iff_eq_or_eq_neg.mp he.symm).resolve_left hd.symm
    rw [e]
    apply (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans
    exact (anti_meet hh ha ho hp).trans (by decide)
  exact (meet ha hh hp hq he).2.1 ho

end Ray

end Directions
