module

public import Directions.Occupancy.Projection

/-!
# The two-colour problem in an odd-order group

Represent an antipode-free set by the two disjoint sets X and Y obtained
by taking its positive and negative lifts into V. Same-colour pairs give
one sign of direction. Mixed pairs and radial directions give the other.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {A X Y V : Finset ℂˣ} {x y z : ℂˣ}

def samePairs (X Y : Finset ℂˣ) := restricted X ∪ restricted Y
def otherPairs (X Y : Finset ℂˣ) := X*Y ∪ Signed.diagonal (X ∪ Y)
def blanks (X Y : Finset ℂˣ) := Signed.diagonal (X ∪ Y) \ samePairs X Y

variable {k : ℕ}

structure Coloured (V X Y : Finset ℂˣ) (k : ℕ := 1) : Prop where
  group : IsFiniteSubgroup V
  neg : (-1 : ℂˣ) ∉ V
  disj : Disjoint X Y
  sub : X ∪ Y ⊆ V
  cover : V ⊆ samePairs X Y ∪ otherPairs X Y
  bound : (samePairs X Y).card + (otherPairs X Y).card + 2 + k ≤ 2*(X ∪ Y).card

theorem Coloured.flip (h : Coloured V X Y k) : Coloured V Y X k := by
  have h1 : samePairs Y X = samePairs X Y := union_comm .. 
  have h2 : otherPairs Y X = otherPairs X Y := by rw [otherPairs,otherPairs,mul_comm,union_comm Y X]
  refine ⟨h.group,h.neg,h.disj.symm,by rw [union_comm]; exact h.sub,?_,?_⟩
  · rw [h1,h2]
    exact h.cover
  rw [h1,h2,union_comm Y X]
  exact h.bound

theorem Coloured.free (h : Coloured V X Y k) : Signed.Free (-1 : ℂˣ) V := by
  intro x hx hn
  have := h.group.mul_mem hn (h.group.inv_mem hx)
  rw [mul_inv_cancel_right] at this
  exact h.neg this

theorem Coloured.inj (h : Coloured V X Y k) (hx : x ∈ V) (hy : y ∈ V)
    (he : x*x = y*y) : x = y :=
  (sign.roots _ _ he).resolve_right (fun he' => h.free _ hy (he' ▸ hx))

theorem Coloured.size (h : Coloured V X Y k) :
    (Signed.diagonal (X ∪ Y)).card = (X ∪ Y).card :=
  (h.free.mono h.sub).diagonal_card sign

theorem Coloured.count (h : Coloured V X Y k) :
    V.card + 2 + k ≤ (X ∪ Y).card + (blanks X Y).card := by
  have hl := card_le_card h.cover
  have hi : Signed.diagonal (X ∪ Y) ∩ samePairs X Y ⊆ samePairs X Y ∩ otherPairs X Y :=
    subset_inter inter_subset_right (inter_subset_left.trans (subset_union_right ..))
  have := card_le_card hi
  have := h.size
  have := h.bound
  have := card_union_add_card_inter (samePairs X Y) (otherPairs X Y)
  have := card_sdiff_add_card_inter (Signed.diagonal (X ∪ Y)) (samePairs X Y)
  unfold blanks
  omega

theorem Coloured.cap (h : Coloured V X Y k) :
    (samePairs X Y).card+2+k ≤ (X ∪ Y).card := by
  have hl : (Signed.diagonal (X ∪ Y)).card ≤ (otherPairs X Y).card :=
    card_le_card (subset_union_right ..)
  have := h.size
  have := h.bound
  omega

structure Folded (V A X Y : Finset ℂˣ) : Prop where
  odd : OddGroup A V
  free : AntipodeFree (coords A)
  plus : X = A ∩ V
  minus : Y = A.image (-·) ∩ V

theorem Folded.mem_plus (f : Folded V A X Y) : x ∈ X ↔ x ∈ A ∧ x ∈ V := by
  rw [f.plus, mem_inter]

theorem Folded.mem_minus (f : Folded V A X Y) : x ∈ Y ↔ -x ∈ A ∧ x ∈ V := by
  rw [f.minus,mem_inter,mem_image]
  simp [neg_eq_iff_eq_neg]

theorem Folded.disjoint (f : Folded V A X Y) : Disjoint X Y := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hh := (f.mem_plus.mp hx).1
  apply from_free f.free _ hh
  rw [neg_one_mul]
  exact (f.mem_minus.mp hy).1

theorem Folded.sub (f : Folded V A X Y) : X ∪ Y ⊆ V := by
  rw [f.plus,f.minus]
  exact union_subset inter_subset_right inter_subset_right

theorem Folded.cover (f : Folded V A X Y) (hx : x ∈ A) : x ∈ X ∨ -x ∈ Y :=
  (f.odd.cover hx).imp (fun h => f.mem_plus.mpr ⟨hx,h⟩)
    (fun h => f.mem_minus.mpr ⟨by simpa using hx,h⟩)

theorem Folded.diag (f : Folded V A X Y) :
    Signed.diagonal (X ∪ Y) = Signed.diagonal A := by
  ext d
  constructor
  · intro hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    rcases mem_union.mp hu with h|h
    · exact mem_image_of_mem _ (f.mem_plus.mp h).1
    exact mem_image.mpr ⟨_,(f.mem_minus.mp h).1,neg_mul_neg _ _⟩
  intro hd
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  rcases f.cover hu with h|h
  · exact mem_image_of_mem _ (mem_union_left _ h)
  exact mem_image.mpr ⟨_,mem_union_right _ h,neg_mul_neg _ _⟩

theorem Folded.size (f : Folded V A X Y) : (X ∪ Y).card = A.card := by
  rw [← (f.odd.free.mono f.sub).diagonal_card sign,f.diag,
    (from_free f.free).diagonal_card sign]

theorem Folded.same_sub (f : Folded V A X Y) : samePairs X Y ⊆ restricted A := by
  intro d hd
  rcases mem_union.mp hd with h|h
  · obtain ⟨u,hu,v,hv,hn,rfl⟩ := mem_restricted.mp h
    exact mul_mem_restricted (f.mem_plus.mp hu).1 (f.mem_plus.mp hv).1 hn
  obtain ⟨u,hu,v,hv,hn,rfl⟩ := mem_restricted.mp h
  simpa using mul_mem_restricted (f.mem_minus.mp hu).1 (f.mem_minus.mp hv).1
    (neg_injective.ne hn)

theorem Folded.other_sub (f : Folded V A X Y) :
    translate (-1 : ℂˣ) (otherPairs X Y) ⊆ total A := by
  intro z hz
  obtain ⟨d,hd,rfl⟩ := mem_translate_iff.mp hz
  rcases mem_union.mp hd with h|h
  · obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp h
    have hn : u ≠ -v := by
      intro he
      apply f.odd.free v (f.mem_minus.mp hv).2
      rw [neg_one_mul,← he]
      exact (f.mem_plus.mp hu).2
    rw [neg_one_mul,← mul_neg]
    exact mem_union_left _ (mul_mem_restricted (f.mem_plus.mp hu).1 (f.mem_minus.mp hv).1 hn)
  rw [f.diag] at h
  exact mem_union_right _ (mem_translate h)

theorem Folded.mixed_out (f : Folded V A X Y) (hx : x ∈ X) (hy : -y ∈ Y) :
    x*y ∉ V := by
  intro he
  apply f.odd.free (x * -y)
    (f.odd.group.mul_mem (f.mem_plus.mp hx).2 (f.mem_minus.mp hy).2)
  rwa [neg_one_mul,mul_neg,neg_neg]

theorem Folded.blanks_sub (f : Folded V A X Y) : blanks X Y ⊆ missing A := by
  intro z hz
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hz
  rw [f.diag] at hd
  have hv := f.odd.small hd
  refine mem_sdiff.mpr ⟨Signed.diagonal_sub _ hd,fun h => ?_⟩
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_restricted.mp h
  rcases f.cover hx with h|h <;> rcases f.cover hy with k|k
  · exact hn (mem_union_left _ (mul_mem_restricted h k hne))
  · exact f.mixed_out h k hv
  · exact f.mixed_out k h (mul_comm x y ▸ hv)
  exact hn (mem_union_right _ (by simpa only [neg_mul_neg] using mul_mem_restricted h k (neg_injective.ne hne)))

theorem Folded.products (f : Folded V A X Y)
    (hprod : Signed.diagonal A * Signed.diagonal A = V) : (X ∪ Y)*(X ∪ Y) = V := by
  refine eq_of_subset_of_card_le (TwoAtom.prod_sub f.odd.group f.sub f.sub) ?_
  have ht : Signed.diagonal ((X ∪ Y)*(X ∪ Y)) = V := by
    rw [Signed.diagonal_prod,f.diag,hprod]
  exact (congrArg Finset.card ht).symm.le.trans card_image_le

theorem cover_pairs (X Y : Finset ℂˣ) :
    (X ∪ Y)*(X ∪ Y) ⊆ samePairs X Y ∪ otherPairs X Y := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  by_cases he : x = y
  · subst y
    exact mem_union_right _ (mem_union_right _ (mem_image_of_mem (fun w => w*w) hx))
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
  · exact mem_union_left _ (mem_union_left _ (mul_mem_restricted h k he))
  · exact mem_union_right _ (mem_union_left _ (mul_mem_mul h k))
  · exact mem_union_right _ (mem_union_left _ (by rw [mul_comm x y]; exact mul_mem_mul k h))
  exact mem_union_left _ (mem_union_right _ (mul_mem_restricted h k he))

theorem Folded.bound {g : ℕ} (f : Folded V A X Y) (hm : (total A).card+g ≤ 2*A.card) :
    (samePairs X Y).card + (otherPairs X Y).card + g ≤ 2*(X ∪ Y).card := by
  have hx : X ⊆ V := (subset_union_left ..).trans f.sub
  have hy : Y ⊆ V := (subset_union_right ..).trans f.sub
  have hs : samePairs X Y ⊆ V := union_subset
    ((restricted_subset _).trans (TwoAtom.prod_sub f.odd.group hx hx))
    ((restricted_subset _).trans (TwoAtom.prod_sub f.odd.group hy hy))
  have ht : otherPairs X Y ⊆ V := union_subset (TwoAtom.prod_sub f.odd.group hx hy)
    ((Signed.diagonal_sub _).trans (TwoAtom.prod_sub f.odd.group f.sub f.sub))
  have hd := f.odd.free.disjoint.mono hs (translate_mono _ ht)
  have hl := card_le_card (union_subset (f.same_sub.trans
    (show restricted A ⊆ total A from subset_union_left ..)) f.other_sub)
  rw [card_union_of_disjoint hd,card_translate] at hl
  rw [f.size]
  omega

theorem Folded.coloured (f : Folded V A X Y) (hm : (total A).card+3 ≤ 2*A.card)
    (hprod : Signed.diagonal A * Signed.diagonal A = V) : Coloured V X Y :=
  ⟨f.odd.group,f.odd.odd,f.disjoint,f.sub,
    (f.products hprod).symm.subset.trans (cover_pairs X Y),f.bound hm⟩

theorem reduce_colours (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hm : (total A).card+3 ≤ 2*A.card) (hmiss : (missing A).Nonempty)
    (hk : 3*(missing A).card ≤ A.card) :
    ∃ V X Y : Finset ℂˣ, Coloured V X Y ∧ Y.card ≤ X.card ∧
      4*V.card+3 < 4*(X ∪ Y).card+V.card := by
  obtain ⟨V,hv,hprod⟩ := one_odd_group ha h1 hm hmiss hk
  let X := A ∩ V
  let Y := A.image (-·) ∩ V
  have hf : Folded V A X Y := ⟨hv,ha,rfl,rfl⟩
  have hc := hf.coloured hm hprod
  have hd : 4 * V.card+3 < 4*(X ∪ Y).card+V.card := by
    have := hc.count
    have := hf.size
    have := card_le_card hf.blanks_sub
    omega
  rcases le_total Y.card X.card with h|h
  · exact ⟨_,_,_,hc,h,hd⟩
  exact ⟨_,_,_,hc.flip,h,by rwa [union_comm]⟩

end Phase

end Directions
