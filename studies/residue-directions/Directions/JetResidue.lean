/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.JetRoots
public import Directions.JetPrimitive
public import Directions.ResidueFan
public import Directions.LocalMasked

/-!
# A residue-class direction bound independent of the number of classes

The order k is chosen larger than twice the common binomial valuation
bound L. Class indicators reproduce piecewise polynomials of degree
less than k. A specially chosen monic polynomial of degree n−1 cannot
be reproduced to this precision by any polynomial of lower degree.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.MarkedSlope

open LocalHasse

variable {F ι δ : Type*} [Field F] {S : Finset ι} {E : Finset F} {V : Gauge F}
  {x y z : ι → F} {d : ι → ι → δ} {D : Finset δ} {k L p e n : ℕ}

/-- Multiply each class indicator by its own short polynomial. -/
theorem interpolate_pieces (h : Regular S x y) (hc : Covers S x y z E)
    (U : F → F[X]) (hk : 0 < k) (hu : ∀ a ∈ S.image z, (U a).natDegree < k) :
    ∃ Q : F[X], Q.natDegree < E.card+k ∧ ∀ i ∈ S, Q.eval (x i) = (U (z i)).eval (x i) := by
  have get (a : F) : ∃ H : F[X], H.natDegree ≤ E.card ∧
      ∀ i ∈ S, H.eval (x i) = if a = z i then 1 else 0 := by
    apply interpolate (z:=fun i => if a = z i then 1 else 0) h
    intro i hi j hj hij
    apply hc _ hi _ hj
    exact fun he => hij (by simp only [he])
  choose W hd hev using get
  refine ⟨∑ a ∈ S.image z, W a * U a,?_,?_⟩
  · refine (natDegree_sum_le_of_forall_le _ _ (n:=E.card+k-1) ?_).trans_lt (by omega)
    intro a ha
    exact natDegree_mul_le.trans (by have := hd a; have := hu _ ha; omega)
  intro i hi
  rw [eval_finsetSum,sum_eq_single_of_mem (z i) (mem_image_of_mem _ hi)]
  · rw [eval_mul,hev _ _ hi,ite_eq_left rfl,one_mul]
  intro a _ hne
  rw [eval_mul,hev _ _ hi,ite_eq_right hne,zero_mul]

omit [Field F] in
/-- The number of conditions on the derivative fits in its degree. -/
theorem jet_budget (T : Finset F) (s : F → ℕ) (ht : 1 < T.card)
    (hk : 2*L < k) (hs : ∀ a ∈ T, k ≤ s a) (hn : ∑ a ∈ T, s a = n) :
    (∑ a ∈ T, (s a+L-k)) ≤ n-1-k := by
  have he : (∑ a ∈ T, (s a+L-k)) + T.card*k = n + T.card*L := by
    rw [← hn,← sum_const_nat (s:=T) (m:=k) (f:=fun _ => k) (fun _ _ => rfl),
      ← sum_const_nat (s:=T) (m:=L) (f:=fun _ => L) (fun _ _ => rfl),
      ← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun a ha => Nat.sub_add_cancel ((hs _ ha).trans (Nat.le_add_right _ _))
  have hh : T.card * L + k + 1 ≤ T.card * k := by
    have hmul := Nat.mul_le_mul_right (k-L) (show 2 ≤ T.card from ht)
    rw [Nat.mul_sub T.card] at hmul
    omega
  omega

theorem cross_jet (h : Regular S x y) (hc : Covers S x y z E)
    (hr : Residues V S x z) (hm : 1 < (S.image z).card)
    (hk : 2*L < k)
    (hbin : ∀ i : ℕ, k ≤ i → i < S.card →
      (i.choose k : F) ≠ 0 ∧ V.ord (i.choose k : F) ≤ (L:ℤ)) :
    S.card ≤ E.card+k := by
  by_contra! hn
  let T := S.image z
  let A (a : F) := (S.filter fun i => z i = a).image x
  let s (a : F) := (A a).card
  let r (a : F) := s a+L-k
  have ht : T.Nonempty := card_pos.mp (by unfold T; omega)
  have hs (a : F) : s a = (S.filter fun i => z i = a).card :=
    card_image_of_injOn (h.sep.mono (coe_subset.mpr (filter_subset ..)))
  have hmin (a) (ha : a ∈ T) : k ≤ s a := by
    rw [hs]
    exact le_trans (by omega : k ≤ S.card-E.card) (fiber_price h hc ha)
  have hsum : ∑ a ∈ T, s a = S.card := by
    simp only [hs]
    exact (card_eq_sum_card_image z S).symm
  have hcost : (∑ a ∈ T, r a) ≤ S.card-1-k := jet_budget T s hm hk hmin hsum
  obtain ⟨P,hmon,hdeg,hP⟩ := V.jet_test T r ht (by omega : 0 < k)
    (by omega : k ≤ S.card-1) hcost hr.separate (L:=L) (fun i hi hj => hbin i hi (by omega))
  choose! U hu hz hh using hP
  obtain ⟨Q,hq,hval⟩ := interpolate_pieces h hc U (by omega : 0 < k) hu
  have hlt : Q.natDegree < P.natDegree := by omega
  have hf := hmon.sub_of_left (degree_lt_degree hlt)
  have htall : ∑ a ∈ T, s a ≤ (P-Q).natDegree := by
    apply V.orders_le T _ s ht hf.ne_zero hr.separate
    intro a ha b hb
    have hb0 : b ≤ 0 := by
      have he := hb (P-Q).natDegree
      rw [coeff_taylor_natDegree,show (P-Q).leadingCoeff = 1 from hf] at he
      simpa only [V.ord_one] using V.le_ord he one_ne_zero
    have he : r a + k = (A a).card + L :=
      Nat.sub_add_cancel ((hmin _ ha).trans (Nat.le_add_right _ _))
    apply V.jet_gain (A a) a P Q (U a) L _ _ _ _ hb0 hb
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [← hz]
      exact hr.close _ hi
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [hval _ hi,hz]
    · rw [← he]
      exact hz _ ha
    rw [← he]
    exact hh _ ha
  rw [hsum,natDegree_sub_eq_left_of_natDegree_lt hlt,hdeg] at htall
  omega

theorem cross_loss [CharZero F] (h : Regular S x y) (hp : Place V p e)
    (hc : Covers S x y z E) (hr : Residues V S x z)
    (hm : 1 < (S.image z).card) (hn : S.card ≤ n) :
    S.card ≤ E.card + loss p e n := by
  let j := Nat.log p e
  let L := e*(Nat.log p n-j)
  obtain ⟨k,hk,hu,hd⟩ := next_multiple (pow_pos hp.prime.pos j) (2*L)
  have hh := multiple_binomial (n:=n) V hp.prime hp.positive hp.value hd
  have he := cross_jet h hc hr hm hk (fun i hi hj => hh _ hi (hj.le.trans hn))
  unfold loss
  unfold L j at hu
  omega

theorem Drawing.cross_loss [CharZero F] (h : Drawing S x y d) (hp : Place V p e)
    (hy : ∀ i ∈ S, V.ge 0 (y i)) (hr : Residues V S x z)
    (hc : LabelCover S d z D) (hm : 1 < (S.image z).card) (hn : S.card ≤ n) :
    S.card ≤ D.card + loss p e n := by
  obtain ⟨x',E,hg,hz,he,hE⟩ := h.chart hp.small hy hr hc
  exact (MarkedSlope.cross_loss hg hp hE hz hm hn).trans (Nat.add_le_add_right he _)

end Directions.MarkedSlope
