module

public import Lift30.Background.Structure.PolarSignature

/-!
# A finite list for the last exceptional direction count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Trim

variable {P Q A : Finset ℂ} {p : ℂ} {n k h C r : ℕ}

/-- The algebraic search space for a single polygon order. -/
def samples (n h : ℕ) : Finset (Finset ℂ) :=
  (((roots h).powersetCard (n-2)) ×ˢ (poles h)).image fun a => Trim.figure a.1 a.2

theorem mem_samples :
    P ∈ samples n h ↔ ∃ A ⊆ roots h, A.card = n-2 ∧ ∃ p ∈ poles h, Trim.figure A p = P := by
  simp only [samples,mem_image,Prod.exists,mem_product,mem_powersetCard]
  exact ⟨fun ⟨A,p,⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ => ⟨A,h₁,h₂,p,h₃,h₄⟩,
    fun ⟨A,h₁,h₂,p,h₃,h₄⟩ => ⟨A,p,⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩⟩

def Accept (n k h : ℕ) (P : Finset ℂ) : Prop :=
  40 < h ∧ Even h ∧ h+2 < 2*(n-2) ∧ General P ∧ P.card = n ∧
  (innerPoints P).card = k ∧ (lines P).card = 2*n-2 ∧
  ((P.filter (fun x => ‖x‖ ≠ 1)).card = 2)

open scoped Classical in
def copies (n k h : ℕ) := (samples n h).filter (Accept n k h)

theorem mem_copies : P ∈ copies n k h ↔ P ∈ samples n h ∧ Accept n k h P := by
  classical
  exact mem_filter

theorem of_copy (hP : P ∈ copies n k h) : ∃ A p, Hidden.Pair P A p h := by
  obtain ⟨ht,hl,he,hd,hg,hc,_,_,hu⟩ := mem_copies.mp hP
  obtain ⟨A,ha,hs,p,_,rfl⟩ := mem_samples.mp ht
  have hh : 0 < h := by omega
  have ho : ‖p‖ ≠ 1 := by
    intro e
    have hem : ((Trim.figure A p).filter (fun x => ‖x‖ ≠ 1)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      apply hn
      rcases Trim.mem.mp hx with rfl|rfl|h
      · rwa [norm_neg]
      · exact e
      exact roots_unit hh (ha h)
    rw [hem,card_empty] at hu
    omega
  have hn : p ≠ 0 := by
    rintro rfl
    rw [Trim.figure,neg_zero,insert_idem] at hc
    have := card_insert_le 0 A
    omega
  exact ⟨A,p,hl,he,OneLayer.of_dense hh ha (by omega),hg,rfl,hn,ho⟩

theorem in_copies (a : Hidden.Pair P A p h) (hc : P.card = n)
    (hi : (innerPoints P).card = k) (he : Even n) (ho : Odd k)
    (hm : (lines P).card = 2*n-2) : P ∈ copies n k h := by
  have hh := a.large
  have hn := a.poly.dense
  have ha := a.card
  have hq := lock a (by rwa [hc]) (by rwa [hi]) (by omega)
  refine mem_copies.mpr ⟨mem_samples.mpr ⟨A,a.poly.sub,by omega,p,hq,a.eq.symm⟩,
    hh,a.even,by omega,a.gen,hc,hi,hm,?_⟩
  have hx : (P.filter (fun x => ‖x‖ ≠ 1)) = {-p,p} := by
    ext x
    rw [mem_filter,a.eq,mem_insert,mem_insert,mem_insert,mem_singleton]
    have hp : x = p → ‖x‖ ≠ 1 := fun e => by rw [e];exact a.off
    have hm : x = -p → ‖x‖ ≠ 1 := fun e => by rw [e,norm_neg];exact a.off
    have hu : x ∈ A → ‖x‖ = 1 := a.unit
    tauto
  rw [hx,card_pair (fun e => a.nz (neg_eq_self.mp e))]

def list (n k r : ℕ) := (Icc n r).biUnion (copies n k)

open scoped Classical in
def classes (n k r : ℕ) := (list n k r).image affineClass

def count (n k r : ℕ) := ((list n k r).image signature).card

theorem pair_of_mem (hP : P ∈ list n k r) : ∃ h A p, Hidden.Pair P A p h := by
  obtain ⟨h,_,ht⟩ := mem_biUnion.mp hP
  exact ⟨h,of_copy ht⟩

theorem classes_sub (n k r : ℕ) :
    (↑(classes n k r) : Set (Set (Finset ℂ))) ⊆ multiClasses n k (2*n-2) := by
  classical
  intro X hX
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hX
  obtain ⟨h,_,ht⟩ := mem_biUnion.mp hP
  obtain ⟨_,_,_,_,hg,hc,hi,hm,_⟩ := mem_copies.mp ht
  exact ⟨_,hg,hc,hi,hm,rfl⟩


theorem image_size {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    (S.image f).card = (S.image g).card := by
  have hf (a) (ha : a ∈ S.image f) := mem_image.mp ha
  choose F hF hF' using hf
  refine card_bij (fun a ha => g (F a ha)) (fun _ ha => mem_image_of_mem _ (hF _ ha)) ?_ ?_
  · intro x hx y hy e
    exact (hF' _ hx).symm.trans (((h _ (hF _ hx) _ (hF _ hy)).mpr e).trans (hF' _ hy))
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have he := mem_image_of_mem f hy
  exact ⟨_,he,(h _ (hF _ he) _ hy).mp (hF' _ he)⟩

theorem classes_card (n k r : ℕ) : (classes n k r).card = count n k r := by
  classical
  apply image_size (list n k r) affineClass signature
  intro P hP Q hQ
  obtain ⟨_,_,_,a⟩ := pair_of_mem hP
  obtain ⟨_,_,_,b⟩ := pair_of_mem hQ
  exact classify a b

/-- Parameters for which a single pole has too many directions, yet
opposite poles must leave at least two vertices without their antipodes. -/
structure Edge (n k : ℕ) : Prop where
  even : Even n
  odd : Odd k
  many : n ≤ 2*k

theorem forced (hc : 0 < C) (hn : sevenThreshold C ≤ P.card) (hi : 2 ≤ (innerPoints P).card)
    (ha : P.card ≤ C*(P.card-(innerPoints P).card))
    (e : Edge P.card (innerPoints P).card)
    (hg : General P) (hm : (lines P).card = 2*P.card-2) :
    ∃ (F : PlaneMap), ∃ h A p, Hidden.Pair (P.image F) A p h ∧
      P.card ≤ h ∧ (P.image F) ∈ copies P.card (innerPoints P).card h := by
  have hl := (sevenThreshold_large hc).trans hn
  obtain ⟨F,A,p,h,a⟩ := (Hidden.reduction hc hn hg (by omega) hi ha).resolve_left
    (by have := e.many;omega)
  have hf := card_image_of_injective P F.injective
  have hu := card_inner_image F P
  have hv := (card_lines_affine F P).trans hm
  have h' := (needed a (by rw [hf];exact e.even) (by rw [hu];exact e.odd) (by omega)).1
  exact ⟨F,h,_,_,a,by omega,in_copies a hf hu e.even e.odd hv⟩

theorem list_eq (hc : 0 < C) (hn : sevenThreshold C ≤ n) (hi : 2 ≤ k)
    (ha : n ≤ C*(n-k)) (e : Edge n k)
    (bound : ∀ h, n ≤ h → (copies n k h).Nonempty → h ≤ r) :
    multiClasses n k (2*n-2) = ↑(classes n k r) := by
  classical
  refine Set.Subset.antisymm ?_ (classes_sub ..)
  rintro _ ⟨P,hg,rfl,rfl,hm,rfl⟩
  obtain ⟨F,h,_,_,_,hl,hv⟩ := forced hc hn hi ha e hg hm
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨h,mem_Icc.mpr ⟨hl,bound h hl ⟨_,hv⟩⟩,hv⟩,
    affineClass_image F P⟩

theorem finite (hc : 0 < C) (hn : sevenThreshold C ≤ n) (hi : 2 ≤ k)
    (ha : n ≤ C*(n-k)) (e : Edge n k) :
    (multiClasses n k (2*n-2)).Finite ∧ (multiClasses n k (2*n-2)).ncard = count n k (2*n) := by
  have hb (h) (_ : n ≤ h) (hv : (copies n k h).Nonempty) : h ≤ 2*n := by
    obtain ⟨P,hP⟩ := hv
    have := (mem_copies.mp hP).2.2.2.1
    omega
  rw [list_eq hc hn hi ha e hb,Set.ncard_coe_finset,classes_card]
  exact ⟨finite_toSet _,rfl⟩

end Polar

end Directions
