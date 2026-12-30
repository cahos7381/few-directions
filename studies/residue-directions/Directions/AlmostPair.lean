/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.ResidueFan
public import Directions.MissingMask
public import Directions.LocalMasked

/-!
# Robust directional expansion across two residue classes

The number of missing pairs is counted on A × B, without doubling.
Only the smaller class must be larger than the auxiliary degree t.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.MarkedSlope
open LocalHasse

variable {F ι δ : Type*} [Field F] {S A B : Finset ι} {x y : ι → F}
  {V : Gauge F} {d : ι → ι → δ} {D : Finset δ} {a b : F × F} {t p e : ℕ}

def missing (d : ι → ι → δ) (A B : Finset ι) (D : Finset δ) : Finset (ι × ι) :=
  (A ×ˢ B).filter fun u => d u.1 u.2 ∉ D

def hit (x y : ι → F) (u : ι × ι) : F × F :=
  (slope x y u.1 u.2,(ray x y u.1).eval (slope x y u.1 u.2))

theorem Drawing.on_pair (h : Drawing S x y d) (hx : Set.InjOn x ↑S)
    (hA : A ⊆ S) (hB : B ⊆ S) (hd : Disjoint A B)
    (ht : 2 * (missing d A B D).card < (t+1)*(t+2)) :
    ∃ H J : F[X], H.natDegree ≤ D.card+t ∧ J.natDegree ≤ t ∧ J ≠ 0 ∧
      (∀ i ∈ A, H.eval (x i) = 0) ∧ ∀ j ∈ B, H.eval (x j) = J.eval (x j) := by
  obtain ⟨g,hg⟩ := h.decode hx
  let z (i : ι) : F := if i ∈ A then 0 else 1
  let R := (missing d A B D).image (hit x y)
  have hR : 2*R.card < (t+1)*(t+2) := (Nat.mul_le_mul_left 2 card_image_le).trans_lt ht
  have hz (i) (hi : i ∈ A) : z i = 0 := ite_eq_left hi
  have hw (i) (hi : i ∈ B) : z i = 1 := ite_eq_right (disjoint_left.mp hd.symm hi)
  have hr := h.regular hx
  have hc : AlmostCovers (A ∪ B) x y z (D.image g) R := by
    intro i hi j hj hij
    have hi' := union_subset hA hB hi
    have hj' := union_subset hA hB hj
    have hn := ne_of_apply_ne z hij
    by_cases he : d i j ∈ D
    · exact Or.inl (mem_image.mpr ⟨_,he,(hg i hi' j hj' hn).symm⟩)
    right
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact (hij ((hz _ hi).trans (hz _ hj).symm)).elim
    · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,he⟩,rfl⟩
    · have hs : slope x y j i = slope x y i j := by
        rw [hg j hj' i hi' hn.symm,h.symm j i,hg i hi' j hj' hn]
      have he' : d j i ∉ D := by rwa [h.symm j i]
      refine mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,he'⟩,?_⟩
      simp only [hit,hs,hr.agree hi' hj' hn]
    exact (hij ((hw _ hi).trans (hw _ hj).symm)).elim
  obtain ⟨H,J,hH,hJ,hJ',hv⟩ := interpolate_almost (hr.mono (union_subset hA hB)) hc hR
  refine ⟨H,J,hH.trans (Nat.add_le_add_right card_image_le _),hJ,hJ',?_,?_⟩
  · intro i hi
    rw [hv _ (mem_union_left _ hi),hz _ hi,zero_mul]
  intro i hi
  rw [hv _ (mem_union_right _ hi),hw _ hi,one_mul]

theorem Drawing.almost_first [CharZero F] (h : Drawing S x y d) (hp : Place V p e)
    (ha : Cluster V x y A a) (hb : Cluster V x y B b)
    (hA : A ⊆ S) (hB : B ⊆ S) (hu : UnitAt V (a.1-b.1))
    (hw : 2 * (missing d A B D).card < (t+1)*(t+2)) (htA : t < A.card) (htB : t < B.card) :
    A.card + B.card ≤ D.card + 2*t + loss p e S.card := by
  obtain ⟨u,hu',hx⟩ := h.separating hp.small
  have hd := separated_sets hu ha.first hb.first
  obtain ⟨H,J,hH,hJ,hJ',h₀,h₁⟩ := (h.tilted u).on_pair hx hA hB hd hw
  let w := tilt x y u
  have heA : (A.image w).card = A.card :=
    card_image_of_injOn (hx.mono (coe_subset.mpr hA))
  have heB : (B.image w).card = B.card :=
    card_image_of_injOn (hx.mono (coe_subset.mpr hB))
  have hn := card_le_card (union_subset hA hB)
  rw [card_union_of_disjoint hd] at hn
  rw [← heA] at htA hn ⊢
  rw [← heB] at htB hn ⊢
  unfold loss
  rw [← add_assoc]
  apply masked_two V hp.prime hp.positive hp.value (A.image w) (B.image w) a.1 b.1
    H J (sub_ne_zero.mp hu.1) hu.2 _ _ htA htB hn hH hJ hJ'
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact h₀ i hi
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact h₁ i hi
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [show w i = x i + u * y i from rfl,add_sub_right_comm]
    exact V.ge_add (ha.first _ hi) (V.ge_mul hu' (ha.y_int hi))
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [show w i = x i + u * y i from rfl,add_sub_right_comm]
    exact V.ge_add (hb.first _ hi) (V.ge_mul hu' (hb.y_int hi))

theorem Drawing.almost_pair [CharZero F] (h : Drawing S x y d) (hp : Place V p e)
    (ha : Cluster V x y A a) (hb : Cluster V x y B b)
    (hA : A ⊆ S) (hB : B ⊆ S) (hu : Separated V a b)
    (hw : 2 * (missing d A B D).card < (t+1)*(t+2)) (htA : t < A.card) (htB : t < B.card) :
    A.card + B.card ≤ D.card + 2*t + loss p e S.card :=
  hu.elim (fun u => h.almost_first hp ha hb hA hB u hw htA htB)
    (fun u => h.swap.almost_first hp ha.swap hb.swap hA hB u hw htA htB)

end Directions.MarkedSlope
