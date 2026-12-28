module

public import Directions.Margin.Sift27Anchor

/-!
# Three distinct common anchors for a dense subfamily
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}
variable {s : ℂ → ℂ} {x' y' z' : ℂ}
open Dilations
variable {E F : Finset (ℂ × ℂ)} {K D₀ : ℕ} {Q : Finset Five}

def tripod (K : ℕ) := step (step (step K))

theorem step_pos (h : 0 < K) : 0 < step K := by unfold step; positivity
theorem step_ge (K : ℕ) : K ≤ step K := by
  unfold step
  nlinarith
theorem tripod_pos (h : 0 < K) : 0 < tripod K := step_pos (step_pos (step_pos h))

theorem anchors (he : E ⊆ P ×ˢ P) (hp : 0 < P.card) (hn : tripod K ≤ P.card)
    (hd : P.card^2 ≤ K*E.card) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ F ⊆ E, P.card^2 ≤ tripod K * F.card ∧
      ∀ e ∈ F, (a,e.2) ∈ E ∧ (b,e.2) ∈ E ∧ (c,e.2) ∈ E := by
  have h₂ := (step_ge (step (step K))).trans hn
  have h₁ := (step_ge (step K)).trans h₂
  obtain ⟨a,_,ha⟩ := anchor he hp h₁ hd
  obtain ⟨b,_,hb⟩ := anchor ((chop_sub E a).trans he) hp h₂ ha
  obtain ⟨c,_,hc⟩ := anchor ((chop_sub _ b).trans ((chop_sub E a).trans he)) hp hn hb
  let F := chop (chop (chop E a) b) c
  have hf : P.card^2 ≤ tripod K * F.card := hc
  obtain ⟨e,he'⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hp 2).trans_le hf))
  have hca := (chop_spec (chop_spec he').2.1).1
  have hcb := (chop_spec (chop_spec he').2.1).2.2
  have hba := (chop_spec (chop_spec he').1).2.1
  refine ⟨a,b,c,(chop_spec hba).2.2.symm,(chop_spec hca).2.2.symm,hcb.symm,F,
    (chop_sub _ _).trans ((chop_sub _ _).trans (chop_sub _ _)),hf,?_⟩
  intro w hw
  have hwa := (chop_spec (chop_spec hw).1).1
  have hwb := (chop_spec (chop_spec hw).1).2.1
  have hwc := (chop_spec (chop_spec hw).2.1).1
  exact ⟨(chop_spec hwa).2.1,(chop_spec hwb).1,(chop_spec hwc).1⟩

theorem column_size (he : E ⊆ P ×ˢ P) (hp : 0 < P.card)
    (hd : P.card^2 ≤ K*E.card) : P.card ≤ K*(E.image Prod.snd).card := by
  have hsub : E ⊆ P ×ˢ E.image Prod.snd :=
    fun e h => mem_product.mpr ⟨(mem_product.mp (he h)).1,mem_image_of_mem Prod.snd h⟩
  have hcard := card_le_card hsub
  rw [card_product] at hcard
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [hd,Nat.mul_le_mul_left K hcard]

theorem set_columns (he : E ⊆ P ×ˢ P) : E.image Prod.snd ⊆ P := by
  intro y hy
  obtain ⟨e,h,rfl⟩ := mem_image.mp hy
  exact (mem_product.mp (he h)).2

end Directions.BandGap.Sift
