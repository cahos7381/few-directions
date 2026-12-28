module

public import Directions.Classification.Escape28ChainsCross

/-!
# Parameterized Szemerédi–Trotter estimate for chains in separated strips
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28
open Directions.ST Wiring

variable {ι : Type*} {P : Finset ℂ} {I J : Finset ι} {F : ι → Finset ℂ} {k : ℕ}
variable {E : Finset Seg} {i j : ι}

/-- Families are indexed by strips, with one set of representatives in each. -/
structure Family (P : Finset ℂ) (I : Finset ι) (F : ι → Finset ℂ) : Prop where
  regular : Regular P
  sub : ∀ i ∈ I, F i ⊆ P
  apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Apart (F i) (F j)

theorem Family.restrict (h : Family P I F) (hs : J ⊆ I) : Family P J F :=
  ⟨h.regular, fun i hi => h.sub i (hs hi),
    fun i hi j hj => h.apart i (hs hi) j (hs hj)⟩

theorem Family.sep (h : Family P I F) (hi : i ∈ I) : Set.InjOn Complex.re ↑(F i) :=
  h.regular.sep.mono (show (↑(F i) : Set ℂ) ⊆ ↑P from fun _ h' => h.sub _ hi h')

theorem Family.edges (h : Family P I F) :
    ∃ E : Finset Seg, (∀ e ∈ E, ∃ i ∈ I, Link (F i) e) ∧
      (∑ i ∈ I, (F i).card) ≤ E.card + I.card := by
  choose! A hA using fun i hi => chain (h.sep (i := i) hi)
  have hd : Set.PairwiseDisjoint ↑I A := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro e he hf
    exact (h.apart _ hi _ hj hne).exclusive ((hA _ hi).1 _ he) ((hA _ hj).1 _ hf)
  refine ⟨I.biUnion A,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    exact ⟨i,hi,(hA _ hi).1 _ he⟩
  · rw [card_biUnion hd]
    have hm := sum_le_sum (s := I) (f := fun i => (F i).card)
      (g := fun i => (A i).card + 1) fun i hi => (hA _ hi).2
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] using hm

theorem Family.pairs_bound (h : Family P I F)
    (hE : ∀ e ∈ E, ∃ i ∈ I, Link (F i) e) : (pairs E).card ≤ I.card^2 := by
  rcases I.eq_empty_or_nonempty with hi|hi
  · have he : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      simpa [hi] using hE _ he
    simp [he,pairs]
  let : Nonempty ι := ⟨hi.choose⟩
  choose! index hidx using hE
  let tag := fun w : Seg × Seg => (index w.1,index w.2)
  have hs : (pairs E).image tag ⊆ I ×ˢ I := by
    intro u hu
    obtain ⟨⟨e,f⟩,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨he,hf,_⟩ := mem_pairs.mp hw
    exact mem_product.mpr ⟨(hidx _ he).1,(hidx _ hf).1⟩
  have hi' : Set.InjOn tag ↑(pairs E) := by
    rintro ⟨e,f⟩ hu ⟨g,t⟩ hv hw
    obtain ⟨he,hf,ha⟩ := mem_pairs.mp hu
    obtain ⟨hg,ht,hb⟩ := mem_pairs.mp hv
    obtain ⟨hi,hel⟩ := hidx _ he
    obtain ⟨hj,hfl⟩ := hidx _ hf
    have hne : index e ≠ index f := by
      intro eq
      rw [← eq] at hfl
      obtain ⟨hn,_,_,a,b,c,d⟩ := ha
      exact hn (congrArg (fun z => z.l.re) (hel.unique hfl (h.sep hi) a b c d))
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hw
    have hgl := (hidx _ hg).2
    have htl := (hidx _ ht).2
    rw [← h₁] at hgl
    rw [← h₂] at htl
    exact Prod.ext_iff.mpr ((h.apart _ hi _ hj hne).once
      (h.sep hi) (h.sep hj) hel hfl hgl htl ha hb)
  rw [← card_image_of_injOn hi',sq,← card_product]
  exact card_le_card hs

theorem Family.incidence (h : Family P I F) (hk : 0 < k) :
    k^2 * (∑ i ∈ I, (F i).card) ≤ k^2*I.card + 3*k^3*P.card + I.card^2 := by
  obtain ⟨E,hE,he⟩ := h.edges
  have hp : ∀ e ∈ E, Proper P e := by
    intro e he
    obtain ⟨i,hi,hl⟩ := hE _ he
    exact hl.proper h.regular.gen (h.sub _ hi)
  have hc : k^2*E.card ≤ 3*k^3*P.card + I.card^2 := by
    apply le_trans _ (Nat.add_le_add_left (h.pairs_bound hE) _)
    apply crossing_mean hk E P (pairs E) (P := P) ends (fun x => {x})
      (fun t => ends t.1 ∪ ends t.2) (fun e he => (hp _ he).ends_pair)
      (fun x hx => ⟨singleton_subset_iff.mpr hx,card_singleton _⟩) _ (fun X _ => induced hp X)
    rintro ⟨e,f⟩ ht
    obtain ⟨he,hf,h⟩ := mem_pairs.mp ht
    exact h.support (hp _ he) (hp _ hf)
  have h' := Nat.mul_le_mul_left (k^2) he
  rw [mul_add] at h'
  omega

end Directions.BandGap.Escape28
