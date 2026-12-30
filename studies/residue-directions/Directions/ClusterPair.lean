/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.DirectionChart
public import Directions.LocalHasse

/-!
# Two clusters with distinct reductions

A pair of occupied residue positions uses almost as many directions as
the total size of the two clusters. Disjointness of two such direction
sets can be tested on their residue vectors.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.MarkedSlope

open LocalHasse

variable {F ι δ : Type*} [Field F] {S A B P Q : Finset ι}
  {V : Gauge F} {x y : ι → F} {d : ι → ι → δ} {n k L : ℕ}
  {a b c f : F × F} {u v : F}

theorem local_of_binomial (V : Gauge F) (hk : 0 < k)
    (hbin : ∀ i : ℕ, k ≤ i → i ≤ n →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (L:ℤ)) :
    LocalBound V n k L :=
  fun A C H hc hh hd => LocalHasse.bound V A C H k L hc hh hk
    fun i hi hi' => hbin i hi (hi'.trans hd)

def across (d : ι → ι → δ) (A B : Finset ι) : Finset δ :=
  (A ×ˢ B).image (fun p => d p.1 p.2)

def allDirs (d : ι → ι → δ) (S : Finset ι) : Finset δ :=
  ((S ×ˢ S).filter fun p => p.1 ≠ p.2).image (fun p => d p.1 p.2)

theorem across_sub (d : ι → ι → δ) (hA : A ⊆ S) (hB : B ⊆ S) (hd : Disjoint A B) :
    across d A B ⊆ allDirs d S := by
  intro t ht
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ht
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hA hi,hB hj⟩,?_⟩,rfl⟩
  exact fun he => disjoint_left.mp hd hi ((show i = j from he).symm ▸ (show j ∈ B from hj))

/-- A nonzero residue, including an explicit check that the field
element is not zero. -/
def UnitAt (V : Gauge F) (u : F) : Prop := u ≠ 0 ∧ V.ord u = 0

def Separated (V : Gauge F) (a b : F × F) : Prop :=
  UnitAt V (a.1-b.1) ∨ UnitAt V (a.2-b.2)

def Wide (V : Gauge F) (a b c f : F × F) : Prop :=
  UnitAt V ((a.1-b.1)*(c.2-f.2) - (a.2-b.2)*(c.1-f.1))

structure Cluster (V : Gauge F) (x y : ι → F) (A : Finset ι) (a : F × F) : Prop where
  occupied : A.Nonempty
  integralX : V.ge 0 a.1
  integralY : V.ge 0 a.2
  first : ∀ i ∈ A, V.ge 1 (x i - a.1)
  second : ∀ i ∈ A, V.ge 1 (y i - a.2)

theorem Cluster.x_int (h : Cluster V x y A a) {i : ι} (hi : i ∈ A) : V.ge 0 (x i) := by
  simpa using V.ge_add (V.ge_of_le (by decide : (0:ℤ) ≤ 1) (h.first _ hi)) h.integralX

theorem Cluster.y_int (h : Cluster V x y A a) {i : ι} (hi : i ∈ A) : V.ge 0 (y i) := by
  simpa using V.ge_add (V.ge_of_le (by decide : (0:ℤ) ≤ 1) (h.second _ hi)) h.integralY

theorem Cluster.swap (h : Cluster V x y A a) : Cluster V y x A a.swap :=
  ⟨h.occupied,h.integralY,h.integralX,h.second,h.first⟩

theorem UnitAt.outside (h : UnitAt V u) : ¬ V.ge 1 u := fun hg => by
  have hh := V.le_ord hg h.1
  rw [h.2] at hh
  omega

theorem separated_sets (hu : UnitAt V (u-v))
    (ha : ∀ i ∈ A, V.ge 1 (x i-u)) (hb : ∀ i ∈ B, V.ge 1 (x i-v)) : Disjoint A B := by
  apply disjoint_left.mpr
  intro i hi hj
  have ht := V.ge_sub (hb _ hj) (ha _ hi)
  rw [sub_sub_sub_cancel_left] at ht
  exact hu.outside ht

theorem Separated.disjoint (hu : Separated V a b)
    (ha : Cluster V x y A a) (hb : Cluster V x y B b) : Disjoint A B :=
  hu.elim (fun h => separated_sets h ha.first hb.first)
    (fun h => separated_sets h ha.second hb.second)

theorem Drawing.across_first [CharZero F] (h : Drawing S x y d)
    (hp : ∃ t : F, t ≠ 0 ∧ V.ge 1 t)
    (hc : LocalBound V n k L) (hn : S.card ≤ n)
    (ha : Cluster V x y A a) (hb : Cluster V x y B b)
    (hA : A ⊆ S) (hB : B ⊆ S) (hu : UnitAt V (a.1-b.1)) :
    A.card + B.card ≤ (across d A B).card + (k+2*L) := by
  let z := fun i => if i ∈ A then a.1 else b.1
  have hd := separated_sets hu ha.first hb.first
  have hz (i) (hi : i ∈ A) : z i = a.1 := ite_eq_left hi
  have hw (i) (hi : i ∈ B) : z i = b.1 := ite_eq_right (disjoint_left.mp hd.symm hi)
  have he : (A ∪ B).image z = {a.1,b.1} := by
    ext t
    simp only [mem_image,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,hi | hi,rfl⟩
      · exact .inl (hz i hi)
      · exact .inr (hw i hi)
    rintro (rfl | rfl)
    · obtain ⟨i,hi⟩ := ha.occupied
      exact ⟨i,.inl hi,hz _ hi⟩
    obtain ⟨i,hi⟩ := hb.occupied
    exact ⟨i,.inr hi,hw _ hi⟩
  have hv : Residues V (A ∪ B) x z := by
    constructor
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rw [hz _ hi]
        exact ha.first _ hi
      rw [hw _ hi]
      exact hb.first _ hi
    rw [he]
    simp only [mem_insert,mem_singleton]
    rintro w (rfl | rfl) t (rfl | rfl) hh
    · exact (hh rfl).elim
    · exact hu.2
    · rw [← neg_sub a.1 b.1,V.ord_neg,hu.2]
    · exact (hh rfl).elim
  have hd' : LabelCover (A ∪ B) d z (across d A B) := by
    intro i hi j hj hij
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact (hij ((hz i hi).trans (hz j hj).symm)).elim
    · exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
    · exact mem_image.mpr ⟨(j,i),mem_product.mpr ⟨hj,hi⟩,h.symm j i⟩
    exact (hij ((hw i hi).trans (hw j hj).symm)).elim
  have hsub := union_subset hA hB
  rw [← card_union_of_disjoint hd]
  exact (h.mono hsub).two hp
    (fun _ hi => (mem_union.mp hi).elim ha.y_int hb.y_int) hv hd' hc
    ((card_le_card hsub).trans hn) (by rw [he]; simp [sub_ne_zero.mp hu.1])

theorem Drawing.across_pair [CharZero F] (h : Drawing S x y d)
    (hp : ∃ t : F, t ≠ 0 ∧ V.ge 1 t)
    (hc : LocalBound V n k L) (hn : S.card ≤ n)
    (ha : Cluster V x y A a) (hb : Cluster V x y B b)
    (hA : A ⊆ S) (hB : B ⊆ S) (hu : Separated V a b) :
    A.card + B.card ≤ (across d A B).card + (k+2*L) :=
  hu.elim (h.across_first hp hc hn ha hb hA hB)
    (h.swap.across_first hp hc hn ha.swap hb.swap hA hB)

theorem Drawing.across_disjoint (h : Drawing S x y d)
    (ha : Cluster V x y A a) (hb : Cluster V x y B b)
    (hc : Cluster V x y P c) (hf : Cluster V x y Q f)
    (hA : A ⊆ S) (hB : B ⊆ S) (hP : P ⊆ S) (hQ : Q ⊆ S)
    (hu : Wide V a b c f) : Disjoint (across d A B) (across d P Q) := by
  apply disjoint_left.mpr
  intro t ht ht'
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp ht
  obtain ⟨⟨r,s⟩,hn,he⟩ := mem_image.mp ht'
  obtain ⟨hi,hj⟩ := mem_product.mp hm
  obtain ⟨hr,hs⟩ := mem_product.mp hn
  have h₁ := h.same r (hP hr) s (hQ hs) i (hA hi) j (hB hj) he
  have hw := V.ge_sub
    (V.ge_add (V.ge_mul (V.ge_sub (hb.first _ hj) (ha.first _ hi)) (V.ge_sub (hc.y_int hr) (hf.y_int hs)))
      (V.ge_mul (V.ge_sub (hf.second _ hs) (hc.second _ hr)) (V.ge_sub ha.integralX hb.integralX)))
    (V.ge_add (V.ge_mul (V.ge_sub (hb.second _ hj) (ha.second _ hi)) (V.ge_sub (hc.x_int hr) (hf.x_int hs)))
      (V.ge_mul (V.ge_sub (hf.first _ hs) (hc.first _ hr)) (V.ge_sub ha.integralY hb.integralY)))
  apply hu.outside
  simp only [add_zero] at hw
  convert hw using 1
  unfold area at h₁
  linear_combination -h₁

end Directions.MarkedSlope
