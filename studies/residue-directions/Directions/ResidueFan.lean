/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.ClusterPair
public import Directions.LocalBinomial

/-!
# Direction estimates over a discretely valued field in characteristic zero

The residue characteristic, the valuation, and the coordinate field
are parameters, and the estimates are uniform in all three.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.MarkedSlope
open LocalHasse

def loss (p e n : ℕ) : ℕ := p^(Nat.log p e) + 2*(e*(Nat.log p n - Nat.log p e))

def cost (e n : ℕ) : ℕ := e*(2+Nat.log 2 (n/e))

variable {F ι δ τ : Type*} [Field F] [CharZero F] {S A B P Q : Finset ι}
  {V : Gauge F} {x y z : ι → F} {d : ι → ι → δ} {p e n : ℕ}
  {a b c f : F × F} {D : Finset δ}

structure Place (V : Gauge F) (p e : ℕ) : Prop where
  prime : p.Prime
  positive : 0 < e
  value : V.ord (p:F) = (e:ℤ)

theorem Place.bound (hp : Place V p e) (n : ℕ) :
    LocalBound V n (p^(Nat.log p e)) (e*(Nat.log p n - Nat.log p e)) :=
  local_of_binomial V (pow_pos hp.prime.pos _)
    (LocalHasse.binomial V hp.prime hp.positive hp.value _)

theorem Place.small (hp : Place V p e) : ∃ t : F, t ≠ 0 ∧ V.ge 1 t := by
  have he := hp.positive
  exact ⟨(p:F),Nat.cast_ne_zero.mpr hp.prime.ne_zero,Or.inr (by rw [hp.value]; omega)⟩

omit [CharZero F] in
theorem Place.loss_le (hp : Place V p e) (n : ℕ) : loss p e n ≤ 2 * cost e n := by
  have hu := LocalHasse.loss_le hp.prime hp.positive n
  unfold loss cost
  omega

/-- A uniform estimate when the projection takes arbitrarily many residues. -/
theorem Drawing.cross (h : Drawing S x y d) (hp : Place V p e)
    (hy : ∀ i ∈ S, V.ge 0 (y i)) (hr : Residues V S x z)
    (hc : LabelCover S d z D) (hm : 1 < (S.image z).card) :
    (S.card - D.card)^2 ≤ S.card * cost e S.card := by
  have hu := h.uniform hp.small hy hr hc (hp.bound S.card) le_rfl hm
  rw [sq]
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.le_add_right _ _) _)).trans
    (hu.trans (Nat.mul_le_mul_left _ (LocalHasse.loss_le hp.prime hp.positive S.card)))

theorem Drawing.pair (h : Drawing S x y d) (hp : Place V p e)
    (ha : Cluster V x y A a) (hb : Cluster V x y B b)
    (hA : A ⊆ S) (hB : B ⊆ S) (hu : Separated V a b) :
    A.card + B.card ≤ (across d A B).card + loss p e S.card :=
  h.across_pair hp.small (hp.bound S.card) le_rfl ha hb hA hB hu

/-- Count a single chosen pair per distinct residual direction.
There need be no relation between the sizes of the individual clusters. -/
theorem Drawing.packing (h : Drawing S x y d) (hp : Place V p e)
    (J : Finset τ) (U W : τ → Finset ι) (a b : τ → F × F)
    (hu : ∀ i ∈ J, U i ⊆ S) (hw : ∀ i ∈ J, W i ⊆ S)
    (ha : ∀ i ∈ J, Cluster V x y (U i) (a i)) (hb : ∀ i ∈ J, Cluster V x y (W i) (b i))
    (hs : ∀ i ∈ J, Separated V (a i) (b i))
    (ht : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Wide V (a i) (b i) (a j) (b j)) :
    (∑ i ∈ J, ((U i).card + (W i).card)) ≤
      (allDirs d S).card + J.card * loss p e S.card := by
  let R (i : τ) := across d (U i) (W i)
  have had : (↑J : Set τ).PairwiseDisjoint R := by
    intro i hi j hj he
    exact h.across_disjoint (ha _ hi) (hb _ hi) (ha _ hj) (hb _ hj)
      (hu _ hi) (hw _ hi) (hu _ hj) (hw _ hj) (ht i hi j hj he)
  have hsub : J.biUnion R ⊆ allDirs d S := by
    intro t ht'
    obtain ⟨i,hi,ht'⟩ := mem_biUnion.mp ht'
    exact across_sub d (hu _ hi) (hw _ hi) ((hs _ hi).disjoint (ha _ hi) (hb _ hi)) ht'
  calc
    _ ≤ ∑ i ∈ J, ((R i).card + loss p e S.card) := sum_le_sum fun i hi =>
      h.pair hp (ha _ hi) (hb _ hi) (hu _ hi) (hw _ hi) (hs _ hi)
    _ = (J.biUnion R).card + J.card * loss p e S.card := by
      simp only [card_biUnion had,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ _ := Nat.add_le_add_right (card_le_card hsub) _

theorem Drawing.fan (h : Drawing S x y d) (hp : Place V p e)
    (J : Finset τ) (U : τ → Finset ι) (b : τ → F × F)
    (hA : A ⊆ S) (ha : Cluster V x y A a) (hu : ∀ i ∈ J, U i ⊆ S)
    (hb : ∀ i ∈ J, Cluster V x y (U i) (b i))
    (hs : ∀ i ∈ J, Separated V a (b i))
    (ht : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Wide V a (b i) a (b j)) :
    J.card * A.card + (∑ i ∈ J, (U i).card) ≤
      (allDirs d S).card + J.card * loss p e S.card := by
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] using
    h.packing hp J (fun _ => A) U (fun _ => a) b (fun _ _ => hA) hu (fun _ _ => ha) hb hs ht

theorem triple_sum {G H I X : Finset δ} {r a b c : ℕ}
    (hg : G ⊆ X) (hh : H ⊆ X) (hi : I ⊆ X)
    (h₁ : Disjoint G H) (h₂ : Disjoint G I) (h₃ : Disjoint H I)
    (ha : a ≤ G.card+r) (hb : b ≤ H.card+r) (hc : c ≤ I.card+r) :
    a + b + c ≤ X.card + 3*r := by
  have hu := card_le_card (union_subset (union_subset hg hh) hi)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h₂,h₃⟩),card_union_of_disjoint h₁] at hu
  omega

/-- A noncollinear triangle after reduction forces a bound on its joint mass.
The three clusters need not exhaust the configuration. -/
theorem Drawing.triangle (h : Drawing S x y d) (hp : Place V p e)
    (ha : Cluster V x y A a) (hb : Cluster V x y B b) (hc : Cluster V x y P c)
    (hA : A ⊆ S) (hB : B ⊆ S) (hP : P ⊆ S)
    (hab : Separated V a b) (hac : Separated V a c) (hbc : Separated V b c)
    (hu : Wide V a b a c) :
    2*(A.card+B.card+P.card) ≤ (allDirs d S).card + 3 * loss p e S.card := by
  have hv : Wide V a b b c := by
    unfold Wide at *
    convert hu using 1
    ring
  have hw : Wide V a c b c := by
    unfold Wide at *
    convert hu using 1
    ring
  have ht := triple_sum (across_sub d hA hB (hab.disjoint ha hb))
    (across_sub d hA hP (hac.disjoint ha hc)) (across_sub d hB hP (hbc.disjoint hb hc))
    (h.across_disjoint ha hb ha hc hA hB hA hP hu)
    (h.across_disjoint ha hb hb hc hA hB hB hP hv)
    (h.across_disjoint ha hc hb hc hA hP hB hP hw)
    (h.pair hp ha hb hA hB hab) (h.pair hp ha hc hA hP hac) (h.pair hp hb hc hB hP hbc)
  omega

theorem Drawing.three_arms (h : Drawing S x y d) (hp : Place V p e)
    (ha : Cluster V x y A a) (hb : Cluster V x y B b)
    (hc : Cluster V x y P c) (hf : Cluster V x y Q f)
    (hA : A ⊆ S) (hB : B ⊆ S) (hP : P ⊆ S) (hQ : Q ⊆ S)
    (hab : Separated V a b) (hac : Separated V a c) (haf : Separated V a f)
    (hu : Wide V a b a c) (hv : Wide V a b a f) (hw : Wide V a c a f) :
    3*A.card+B.card+P.card+Q.card ≤ (allDirs d S).card + 3*loss p e S.card := by
  have ht := triple_sum (across_sub d hA hB (hab.disjoint ha hb))
    (across_sub d hA hP (hac.disjoint ha hc)) (across_sub d hA hQ (haf.disjoint ha hf))
    (h.across_disjoint ha hb ha hc hA hB hA hP hu)
    (h.across_disjoint ha hb ha hf hA hB hA hQ hv)
    (h.across_disjoint ha hc ha hf hA hP hA hQ hw)
    (h.pair hp ha hb hA hB hab) (h.pair hp ha hc hA hP hac) (h.pair hp ha hf hA hQ haf)
  omega

end Directions.MarkedSlope
