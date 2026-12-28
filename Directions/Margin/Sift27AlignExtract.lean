module

public import Directions.Margin.Sift27Columns

/-!
# A dense parallel family contains a dense subset following a single homothety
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
variable {f g h : ℂ → ℂ} {i j l : ℂ}
open Wiring.Sectors

theorem Parallel.extract (p : Parallel P E f g h) (hg : General P)
    (hp : 0 < P.card) (hm : (lines P).card ≤ 2*P.card) (hc : ¬Chief P 2)
    (hn : curveLimit (tripod K) ≤ P.card) (hn' : 2*tripod K ≤ P.card)
    (hd : P.card^2 ≤ K*E.card) :
    ∃ k a u, ∃ X ⊆ E, P.card^2 ≤ 2*tripod K * X.card ∧
      ∀ x y, (x,y) ∈ X → g x = move k a u (f x) ∧ h y = move k a u y := by
  obtain ⟨i,j,l,hij,hil,hjl,F,hF,hsize,hall⟩ := anchors p.sub hp (by omega) hd
  have hsub := hF.trans p.sub
  have hwide := column_size hsub hp hsize
  have hnc := exclude_conic hg hp hm hc hn (set_columns hsub) hwide
  have hcol : ∀ y ∈ F.image Prod.snd, (i,y) ∈ E ∧ (j,y) ∈ E ∧ (l,y) ∈ E := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact hall e he
  obtain ⟨k,a,u,hmove⟩ := p.columns hg hnc
    (card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le hwide))) hij hil hjl hcol
  let X := F.filter fun e => g e.1 = move k a u (f e.1)
  refine ⟨k,a,u,X,(filter_subset _ _).trans hF,?_,?_⟩
  · have hl := p.lose hg hF hmove
    have he : X.card + (F.filter fun e => g e.1 ≠ move k a u (f e.1)).card = F.card :=
      card_filter_add_card_filter_not ..
    have ht : F.card ≤ X.card + P.card := by omega
    linarith only [hsize,Nat.mul_le_mul_left (tripod K) ht,Nat.mul_le_mul_right P.card hn']
  · intro x y he
    obtain ⟨hxy,hfit⟩ := mem_filter.mp he
    exact ⟨hfit,hmove _ (mem_image_of_mem Prod.snd hxy)⟩

end Directions.BandGap.Sift
