module

public import Lift30.Background.Structure.StableParity

/-!
# At most one squared error term from pairs of exceptional points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Trim

variable {P A I : Finset ℂ} {D h : ℕ}

theorem round_card (I : Finset ℂ) : (codes (insert 0 (both I))).card ≤ I.card^2 := by
  induction I using Finset.induction_on with
  | empty => simp [both,negs,codes]
  | @insert p I hp ih =>
    let J := insert (0 : ℂ) (both I)
    have hj : SymmetricAtZero J := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simp [J]
      exact mem_insert_of_mem ((symmetric I x).mpr hx)
    have he : insert 0 (both (insert p I)) = insert (-p) (insert p J) := by
      ext x
      simp only [J,mem_insert,mem_both,neg_eq_iff_eq_neg]
      tauto
    rw [he,card_insert_of_notMem hp]
    by_cases hm : p ∈ J
    · rw [insert_eq_of_mem hm,insert_eq_of_mem (hj p hm)]
      exact ih.trans (Nat.pow_le_pow_left (by omega) _)
    have hn : p ≠ 0 := fun h => hm (by rw [h];exact mem_insert_self ..)
    have ht : -p ∉ insert p J := by
      intro hh
      rcases mem_insert.mp hh with hh|hh
      · exact hn (neg_eq_self.mp hh)
      exact hm (by simpa using hj _ hh)
    have hs : (insert p J).image (fan (-p)) ⊆ J.image (fan p) := by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      rcases mem_insert.mp hx with rfl|hx
      · rw [opposite_axis hn]
        exact mem_image_of_mem _ (mem_insert_self ..)
      exact mem_image.mpr ⟨-x,hj x hx,Filling.neg_fan _ _⟩
    rw [codes_insert ht,codes_insert hm,union_eq_left.mpr (hs.trans subset_union_right)]
    have hl : J.card ≤ 2*I.card+1 := by
      have hu := card_union_le I (negs I)
      rw [negs_size] at hu
      exact (card_insert_le ..).trans (Nat.add_le_add_right (by rw [two_mul];exact hu) _)
    have hc : (J.image (fan p)).card ≤ 2*I.card+1 := card_image_le.trans hl
    apply (card_union_le ..).trans
    change (codes J).card ≤ _ at ih
    linarith only [ih,hc]

theorem Poles.extra (i : Poles P A I D) : (codes (P \ A)).card ≤ (D-1)^2 := by
  have h : P \ A ⊆ insert 0 (both I) := by
    intro x hx
    by_cases he : x = 0
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_both.mpr (i.cover _ (mem_erase.mpr ⟨he,hx⟩)))
  rw [←i.count]
  exact (card_le_card (codes_mono h)).trans (round_card _)

theorem Poles.cross (b : Layered P A D h) (i : Poles P A I D)
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ P \ A) :
    code (x-y) ∈ codes A ∪ I.biUnion (fun p => (targets P A p).image (fan p)) := by
  by_cases hz : y = 0
  · rw [hz,sub_zero,code_unit (b.main.onCurve _ hx),Trim.old b.pos b.even b.layer,pow_two]
    exact mem_union_left _ (mul_mem_roots b.pos (b.layer.sub hx) (b.layer.sub hx))
  apply mem_union_right
  rcases i.cover _ (mem_erase.mpr ⟨hz,hy⟩) with hp|hp
  · refine mem_biUnion.mpr ⟨y,hp,mem_image_of_mem (fan y) ?_⟩
    unfold targets
    split
    · exact mem_both.mpr (Or.inl hx)
    exact hx
  refine mem_biUnion.mpr ⟨-y,hp,mem_image.mpr ⟨-x,?_,?_⟩⟩
  · rw [targets,neg_neg,ite_eq_left (mem_sdiff.mp hy).1]
    exact mem_both.mpr (Or.inr (by rwa [neg_neg]))
  rw [Filling.neg_fan,neg_neg];rfl

theorem Poles.upper (b : Layered P A D h) (i : Poles P A I D) :
    (codes P).card ≤ h + (D-1)*A.card + (twins P I).card * imbalance A + (D-1)^2 := by
  let F := fun p => (targets P A p).image (fan p)
  have hsub : codes P ⊆ (codes A ∪ I.biUnion F) ∪ codes (P \ A) := by
    intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
    by_cases h₁ : x ∈ A
    · apply mem_union_left
      by_cases h₂ : y ∈ A
      · exact mem_union_left _ (code_sub_mem h₁ h₂ hne)
      exact i.cross b h₁ (mem_sdiff.mpr ⟨hy,h₂⟩)
    have h₃ := mem_sdiff.mpr ⟨hx,h₁⟩
    by_cases h₂ : y ∈ A
    · rw [code_sub_swap]
      exact mem_union_left _ (i.cross b h₂ h₃)
    exact mem_union_right _ (code_sub_mem h₃ (mem_sdiff.mpr ⟨hy,h₂⟩) hne)
  have hc : (I.biUnion F).card ≤ ∑ p ∈ I, (targets P A p).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  rw [targets_sum,i.count] at hc
  linarith only [card_le_card hsub,card_union_le (codes A ∪ I.biUnion F) (codes (P \ A)),
    card_union_le (codes A) (I.biUnion F),i.extra,hc,b.layer.card b.pos]

def twincount (P A : Finset ℂ) (D : ℕ) :=
  ((P \ A).erase 0).card - (D-1)

def estimate (P A : Finset ℂ) (D h : ℕ) :=
  h + (D-1)*A.card + twincount P A D * imbalance A

theorem Poles.twincount_eq (b : Layered P A D h) (i : Poles P A I D) :
    twincount P A D = (twins P I).card := by
  obtain ⟨he,hd⟩ := i.partition b
  rw [twincount,he,card_union_of_disjoint hd,negs_size,i.count,Nat.add_sub_cancel_left]

theorem Layered.sandwich (b : Layered P A D h) :
    estimate P A D h + 10*(D-1) ≤ (codes P).card + 28*(D-1)^2 ∧
    (codes P).card ≤ estimate P A D h + (D-1)^2 := by
  obtain ⟨I,i⟩ := b.poles
  have hl := i.lower b b.chords (codes_mono b.main.sub)
  rw [b.layer.card b.pos] at hl
  rw [estimate,i.twincount_eq b]
  exact ⟨hl,i.upper b⟩

theorem Layered.holes (b : Layered P A D h) :
    (roots h \ A).card + twincount P A D * imbalance A + 10*(D-1) ≤
      D*(P \ A).card + 28*(D-1)^2 := by
  obtain ⟨I,i⟩ := b.poles
  have hl := i.gap b b.chords (codes_mono b.main.sub)
  rw [b.layer.card b.pos] at hl
  rw [card_sdiff_of_subset b.layer.sub,card_roots b.pos,i.twincount_eq b]
  have := b.layer.size b.pos
  omega

theorem Layered.gap (b : Layered P A D h) :
    D*P.card ≤ (codes P).card + 30*(D-1)^2 + 1 - 7*(D-1) := by
  have e : (D-1)+1 = D := by have := b.two;omega
  have hl := b.sandwich.1
  unfold estimate at hl
  have hv := Nat.mul_le_mul_left (D-1+1) b.main.bound
  rw [e] at hv
  have h : D*P.card + 7*(D-1) ≤ (codes P).card + 30*(D-1)^2 + 1 := by
    generalize hq : D-1 = k at *
    have hc := congrArg (· * (A.card+2*k+1)) e
    linarith only [hv,hc,hl,b.layer.size b.pos,Nat.zero_le (twincount P A D * imbalance A)]
  omega

end LinearBound

end Directions
