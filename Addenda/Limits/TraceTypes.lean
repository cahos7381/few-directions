module

public import Addenda.Limits.TraceSharp
public import Lift30.Background.Structure.Tenth

/-!
# Identifying the number of exceptions from ordinary conics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

theorem large_binomial (hn : 100 ≤ n) : 5*n^2 < n.choose 4 := by
  have hx := Nat.pow_sub_le_descFactorial n 4
  rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 4 = 24 by decide] at hx
  have ht := Nat.pow_le_pow_left (show n ≤ 2*(n+1-4) by omega) 4
  rw [mul_pow] at ht
  have hi := Nat.mul_le_mul_right (n^2) (Nat.pow_le_pow_left hn 2)
  have hp : 0 < n^2 := pow_pos (by omega) _
  linarith only [hi,hx,ht,hp]

theorem Complete.zero_six (a : Complete O A) (ha : 7 ≤ A.card) (hs : O.card ≤ A.card+1) :
    count O 6 = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro B hb hc
  have ht := a.small (mem_all.mp hb) (by intro h;rw [h] at ha;omega)
  rw [card_sdiff_of_subset a.sub] at ht
  omega

theorem plus_one (hn : 0 < n) : (n-1).choose 4 + (n-1).choose 5 = n.choose 5 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using (Nat.choose_succ_succ m 4).symm

theorem plus_two (hn : 2 ≤ n) :
    (n-1).choose 4 + (n-2).choose 4 + (n-2).choose 5 = n.choose 5 := by
  rw [add_assoc,←show n-1-1=n-2 by omega,plus_one (by omega),plus_one (by omega)]

/-- The two numerical tests use only the ordinary conics, one with
zero count, one with a single binomial coefficient. -/
def Report (O : Finset ℂ) :=
  (OnConic O ∧ count O 5 = 0 ∧ count O 6 = 0) ∨
  (¬OnConic O ∧ ¬twoAway O ∧ count O 5 = (O.card-1).choose 4 ∧ count O 6 = 0) ∨
  (twoAway O ∧ (O.card-1).choose 4 < count O 5 ∧
    count O 5 + 6*count O 6 + (O.card-2).choose 5 = O.card.choose 5 ∧
    ((O.card-12)/2).choose 2 ≤ count O 6 ∧ 6*count O 6 ≤ 5*(O.card-2)^2)

theorem report (hg : General O) (hn : 55002 ≤ O.card) (hm : (lines O).card ≤ 2*O.card)
    (hs : A ⊆ O) (hq : OnConic A) (hA : O.card ≤ A.card+2) : Report O := by
  by_cases he : twoAway O
  · obtain ⟨hi,hu,s,h₁,_,h₂⟩ := interval he hg hs hq hA hn (by omega)
    have hc := large_binomial (n := O.card-2) (by omega)
    have ht := plus_two (n := O.card) (by omega)
    exact Or.inr (Or.inr ⟨he,by omega,hi,(Nat.choose_le_choose _ (by omega)).trans h₂,hu⟩)
  by_cases ho : OnConic O
  · have a : Complete O O := ⟨Subset.refl _,by omega,hg,ho,fun _ h _ => h⟩
    have h₁ := a.identity hg (by omega) (by simp)
    exact Or.inl ⟨ho,by omega,by omega⟩
  have h : ∃ X ⊆ O, OnConic X ∧ O.card ≤ X.card+1 := by
    unfold twoAway at he
    push Not at he
    obtain ⟨X,hx,ht,h⟩ := he
    exact ⟨X,hx,ht,by omega⟩
  obtain ⟨X,hx,ht,hl⟩ := h
  obtain ⟨B,b,hb⟩ := exists_trace hx (hg.mono hx) (by omega) ht
  have hu := card_le_card hb
  have hne : B.card < O.card :=
    lt_of_not_ge (fun h => ho ((eq_of_subset_of_card_le b.sub h) ▸ b.curve))
  have hc : B.card = O.card-1 := by omega
  have h₁ := b.zero_six (by omega) (by omega)
  have h₂ := b.identity hg (by omega) (by rw [card_sdiff_of_subset b.sub];omega)
  rw [hc] at h₂
  have h₃ := plus_one (n := O.card) (by omega)
  exact Or.inr (Or.inl ⟨ho,he,by omega,h₁⟩)


theorem criterion (hn : 55002 ≤ O.card) (hr : Report O) :
    (OnConic O ↔ count O 5 = 0) ∧
    (¬OnConic O ∧ ¬twoAway O ↔ count O 5 = (O.card-1).choose 4) ∧
    (twoAway O ↔ (O.card-1).choose 4 < count O 5) ∧
    (twoAway O ↔ 0 < count O 6) := by
  have hb : 0 < (O.card-1).choose 4 := Nat.choose_pos (by omega)
  have hc : 0 < ((O.card-12)/2).choose 2 := Nat.choose_pos (by omega)
  have h : twoAway O → ¬OnConic O :=
    fun he ho => by have := he _ (Subset.refl _) ho;omega
  rcases hr with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄,h₅⟩ <;> grind

theorem from_alternatives (hg : General O) (hn : 55002 ≤ O.card)
    (hm : (lines O).card ≤ 2*O.card) {F : PlaneMap} (hf : Alternatives (O.image F)) : Report O := by
  obtain ⟨A,hA,hq,he⟩ := hf.two (hg.image_affine F)
  have hs := image_mono F.symm hA
  rw [image_affine_symm] at hs
  exact report hg hn hm hs (hq.image_affine F.symm) (by
    rw [card_image_of_injective _ F.injective] at he
    rwa [card_image_of_injective _ F.symm.injective])

theorem from_convex (hg : General O) (hn : 0 < O.card) (hm : (lines O).card ≤ 2*O.card)
    (hs : A ⊆ O) (hv : ∀ x ∈ A, Vertex A x)
    (ht : (60000 ≤ O.card ∧ A.card+1 = O.card) ∨ 10^15*O.card^3 ≤ A.card^4 ∨
      10^30*O.card^5 ≤ A.card^7 ∨ 10^94*O.card^7 ≤ A.card^10) : Report O := by
  rcases ht with ⟨h₁,h₂⟩|ht
  · obtain ⟨F,hF⟩ := Corners.full hg hs hv h₂ h₁ hm
    exact from_alternatives hg (by omega) hm hF
  have h : ∃ C, 0 < C ∧ sevenThreshold C ≤ O.card ∧ O.card ≤ C*A.card := by
    rcases ht with h|h|h
    · exact convex_power (card_le_card hs) hn h
    · exact convex_seventh (card_le_card hs) hn h
    exact convex_tenth (card_le_card hs) hn h
  obtain ⟨C,hC,hl,hv'⟩ := h
  have hx := (sevenThreshold_large hC).trans hl
  obtain ⟨F,hF⟩ := alternatives hC hl hg hm hs hv hv'
  exact from_alternatives hg (by omega) hm hF

end Trace

end Directions
