module

public import Directions.Reduction.BandGapTangentCuts

/-!
# Recovering the target color in either orientation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {L Q : ℕ} {T : Finset ℝ}
variable {e f : ℂ × ℂ}

abbrev Cell := ℤ × ℤ
abbrev Phase := Fin 2 × Fin 2

def Directed {α : Type} (P : Finset ℂ) (L : ℕ) (c : ℂ → α) (g : ℕ → ℂ → α) :=
  let H := predicted P L (fun _ => c) g
  H ∪ H.image Prod.swap

theorem directed_mem {α : Type} (hp : Regular P) (he : e ∈ P.offDiag)
    {c : ℂ → α} {g : ℕ → ℂ → α}
    (h : c e.2 = g (groupOf P L e) e.1) : e ∈ Directed P L c g := by
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp he
  refine mem_union.mpr ?_
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hn) with hlt|hlt
  · left
    rw [predicted, mem_filter]
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, hlt⟩, .inr h⟩
  · right
    refine mem_image.mpr ⟨(e.2,e.1), ?_, rfl⟩
    rw [predicted, mem_filter]
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩, hlt⟩, .inl ?_⟩
    simpa only [groupOf, tick_symm P e.2 e.1] using h

theorem directed_count {c : ℂ → Cell} {g : ℕ → ℂ → Cell}
    (h : Q*(predicted P L (fun _ => c) g).card < P.card^2) :
    Q*(Directed P L c g).card ≤ 2*P.card^2 := by
  let H := predicted P L (fun _ => c) g
  have hx : (Directed P L c g).card ≤ H.card + H.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hy := Nat.mul_le_mul_left Q hx
  rw [Nat.mul_add] at hy
  unfold H at hy
  omega

/-- At each observer and clean block, a tag identifies the target color. -/
def Decodes (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (L : ℕ) (T : Finset ℝ)
    (c : ℂ → Cell) (a : ℂ → Phase) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, groupOf P L e ∉ cutBlocks P L T →
    groupOf P L e = groupOf P L f → e.1 = f.1 → a e.2 = a f.2 → c e.2 = c f.2

theorem choose_decoders (hp : Regular P) (hE : E ⊆ P.offDiag)
    {c : ℂ → Cell} {a : ℂ → Phase} (hd : Decodes P E L T c a) :
    ∃ g : Phase → ℕ → ℂ → Cell, E ⊆ cutPairs P L T ∪
      univ.biUnion (fun u => Directed P L c (g u)) := by
  have h (u : Phase) (b : ℕ) (x : ℂ) : ∃ v : Cell, ∀ e ∈ E,
      groupOf P L e = b → e.1 = x → a e.2 = u → b ∉ cutBlocks P L T → c e.2 = v := by
    by_cases hx : ∃ f ∈ E, groupOf P L f = b ∧ f.1 = x ∧ a f.2 = u
    · obtain ⟨f,hf,hb,hy,ha⟩ := hx
      refine ⟨c f.2, fun e he hi h₁ h₂ ht => ?_⟩
      exact hd e he f hf (by rw [hi]; exact ht) (hi.trans hb.symm)
        (h₁.trans hy.symm) (h₂.trans ha.symm)
    exact ⟨0, fun e he hi h₁ h₂ _ => False.elim (hx ⟨e,he,hi,h₁,h₂⟩)⟩
  choose g hg using h
  refine ⟨g, fun e he => mem_union.mpr ?_⟩
  by_cases hx : groupOf P L e ∈ cutBlocks P L T
  · exact .inl (mem_filter.mpr ⟨hE he, hx⟩)
  exact .inr (mem_biUnion.mpr ⟨a e.2, mem_univ _, directed_mem hp (hE he)
    (hg _ _ _ e he rfl rfl rfl hx)⟩)

end BandGap

end Directions
