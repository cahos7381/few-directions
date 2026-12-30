module

public import Lift30.Background.Orders.SharedArc

/-!
# Summing absolute estimates before the relative phase has been fixed
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open Chord

variable {A B C E F : Finset ℂ} {p q : ℂ} {h r : ℕ}

theorem Arc.same (a : Arc A h) (b : Arc B h) (hs : Disjoint A B)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) : (A.image (fan p) ∩ B.image (fan p)).card ≤ 18 := by
  have hsub : A.image (fan p) ∩ B.image (fan p) ⊆
      (A.filter fun x => partner p x ∈ B).image (fan p) := by
    intro d hd
    obtain ⟨hd,hd'⟩ := mem_inter.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨y,hy,he⟩ := mem_image.mp hd'
    have hn : x ≠ y := fun e => disjoint_left.mp hs hx (e.symm ▸ hy)
    have hx' := a.unit hx
    have hy' := b.unit hy
    have h₁ := fan_chord (show p ≠ x from fun e => ho (e.symm ▸ hx'))
      (show p ≠ y from fun e => ho (e.symm ▸ hy')) hn he.symm
    rw [code_chord hy' hx' hn.symm] at h₁
    have ht : partner p x = y := by rw [partner,h₁,neg_neg,mul_div_cancel_right₀ _ (unit_ne hx')]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,ht.symm ▸ hy⟩)
  exact ((card_le_card hsub).trans card_image_le).trans (a.pencil b hp ho)

def SplitArc (A : Finset ℂ) (h : ℕ) :=
  ∃ B C, Arc B h ∧ Arc C h ∧ A ⊆ B ∪ C

theorem Arc.split (a : Arc A h) : SplitArc A h := ⟨A,A,a,a,subset_union_left⟩

theorem SplitArc.parts (a : SplitArc A h) :
    ∃ B C, Arc B h ∧ Arc C h ∧ Disjoint B C ∧ A = B ∪ C := by
  obtain ⟨B,C,b,c,hs⟩ := a
  refine ⟨A ∩ B,A \ B,b.side inter_subset_right,c.side ?_,?_,?_⟩
  · intro x hx
    exact (mem_union.mp (hs (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
  ext x
  simp only [mem_inter,mem_sdiff,mem_union];tauto

theorem SplitArc.lower (a : SplitArc A h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    A.card ≤ (A.image (fan p)).card + 54 := by
  obtain ⟨B,C,b,c,hs,rfl⟩ := a.parts
  rw [card_union_of_disjoint hs,image_union]
  have := b.same c hs hp ho
  have := b.lower hp ho
  have := c.lower hp ho
  have := card_union_add_card_inter (B.image (fan p)) (C.image (fan p))
  omega

theorem inter_four (h₁ : (A ∩ E).card ≤ r) (h₂ : (A ∩ F).card ≤ r)
    (h₃ : (B ∩ E).card ≤ r) (h₄ : (B ∩ F).card ≤ r) :
    ((A ∪ B) ∩ (E ∪ F)).card ≤ 4*r := by
  rw [union_inter_distrib_right,inter_union_distrib_left,inter_union_distrib_left]
  apply (card_union_le ..).trans
  have := card_union_le (A ∩ E) (A ∩ F)
  have := card_union_le (B ∩ E) (B ∩ F)
  omega

theorem SplitArc.old (a : SplitArc A h) (b : SplitArc B h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (A.image (fan p) ∩ B).card ≤ 72 := by
  obtain ⟨A₁,A₂,a₁,a₂,_,rfl⟩ := a.parts
  obtain ⟨B₁,B₂,b₁,b₂,_,rfl⟩ := b.parts
  rw [image_union]
  exact inter_four (a₁.old b₁ hp ho) (a₁.old b₂ hp ho)
    (a₂.old b₁ hp ho) (a₂.old b₂ hp ho)

theorem SplitArc.matches (a : SplitArc A h) (b : SplitArc B h)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hq : q ≠ 0) (ho' : ‖q‖ ≠ 1) (hne : p^2 ≠ q^2) :
    (A.image (fan p) ∩ B.image (fan q)).card ≤ 224 := by
  obtain ⟨A₁,A₂,a₁,a₂,_,rfl⟩ := a.parts
  obtain ⟨B₁,B₂,b₁,b₂,_,rfl⟩ := b.parts
  rw [image_union,image_union]
  exact inter_four (a₁.matches b₁ hp ho hq ho' hne) (a₁.matches b₂ hp ho hq ho' hne)
    (a₂.matches b₁ hp ho hq ho' hne) (a₂.matches b₂ hp ho hq ho' hne)

open LinearBound

theorem allowance {I U : Finset ℂ} (S : ℂ → Finset ℂ) (a b c : ℕ)
    (hi : Set.InjOn symmetry ↑I)
    (ha : ∀ p ∈ I, (S p).card ≤ ((S p).image (fan p)).card + a)
    (hb : ∀ p ∈ I, ((S p).image (fan p) ∩ U).card ≤ b)
    (hc : ∀ p ∈ I, ∀ q ∈ I, p^2 ≠ q^2 →
      ((S p).image (fan p) ∩ (S q).image (fan q)).card ≤ 2*c) :
    U.card + (∑ p ∈ I, (S p).card) + c*I.card ≤
      (U ∪ I.biUnion (fun p => (S p).image (fan p))).card +
        (a+b)*I.card + c*I.card^2 := by
  let L := fun p => (S p).image (fan p)
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p I hp ih =>
    have hs := subset_insert p I
    have h₁ := ih (hi.mono (coe_subset.mpr hs)) (fun _ h => ha _ (hs h))
      (fun _ h => hb _ (hs h)) (fun _ h _ h' => hc _ (hs h) _ (hs h'))
    have h₂ : (L p ∩ I.biUnion L).card ≤ I.card*(2*c) := by
      have hsub : L p ∩ I.biUnion L ⊆ I.biUnion (fun q => L p ∩ L q) := by
        intro x hx
        obtain ⟨hu,hx⟩ := mem_inter.mp hx
        obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hu,hx⟩⟩
      exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ (fun q hq =>
        hc p (mem_insert_self ..) q (hs hq)
          (fun he => hp ((hi (mem_insert_self ..) (hs hq) he).symm ▸ hq))))
    have h₃ : (L p ∩ (U ∪ I.biUnion L)).card ≤ b + I.card*(2*c) := by
      rw [inter_union_distrib_left]
      exact (card_union_le ..).trans (Nat.add_le_add (hb _ (mem_insert_self ..)) h₂)
    have h₄ := card_union_add_card_inter (L p) (U ∪ I.biUnion L)
    rw [biUnion_insert,union_left_comm,card_insert_of_notMem hp,sum_insert hp]
    unfold L at *
    linarith only [h₁,h₃,h₄,ha p (mem_insert_self ..)]

end Duo

end Directions
