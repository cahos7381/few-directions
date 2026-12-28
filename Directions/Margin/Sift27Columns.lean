module

public import Directions.Margin.Sift27Aligned

/-!
# Extracting a common image homothety from a dense parallel family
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

theorem Parallel.columns (p : Parallel P E f g h) (hg : General P)
    (hne : ¬OnConic A) (hA : A.Nonempty) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hs : ∀ y ∈ A, (i,y) ∈ E ∧ (j,y) ∈ E ∧ (l,y) ∈ E) :
    ∃ k a u, ∀ y ∈ A, h y = move k a u y := by
  obtain ⟨z,hz⟩ := hA
  obtain ⟨hi,hj,hl⟩ := hs z hz
  have hd := hg.turn_ne (p.frame hi).left (p.frame hj).left (p.frame hl).left
    (p.left hg hi hj hij) (p.left hg hi hl hil) (p.left hg hj hl hjl)
  have hp : ∀ y ∈ A, profile (f i) (f j) (f l) (g i) (g j) (g l) y = 0 := by
    intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := hs y hy
    exact profile_vanish (p.align h₁) (p.align h₂) (p.align h₃)
  obtain ⟨k,h₁,h₂⟩ := profile_scale hd (profile_zero hne hp)
  refine ⟨k,f i,g i,?_⟩
  intro y hy
  obtain ⟨ha,hb,hc⟩ := hs y hy
  exact common_move hd h₁ h₂ (p.align ha) (p.align hb) (p.align hc)

theorem Parallel.fit (p : Parallel P E f g h) (hg : General P)
    (hy : (i,y) ∈ E) (hz : (i,z) ∈ E) (hne : y ≠ z)
    (h₁ : h y = move k a u y) (h₂ : h z = move k a u z) :
    g i = move k a u (f i) := by
  have fy := p.frame hy
  have fz := p.frame hz
  have hd := hg.turn_ne fy.left fy.right fz.right fy.xy fz.xy hne
  have hy' := p.align hy
  have hz' := p.align hz
  rw [h₁] at hy'
  rw [h₂] at hz'
  exact (sub_eq_zero.mp (zero_by_basis hd (align_move hy') (align_move hz'))).symm

theorem Parallel.lose (p : Parallel P E f g h) (hg : General P)
    (hb : F ⊆ E) (hy : ∀ y ∈ F.image Prod.snd, h y = move k a u y) :
    (F.filter fun e => g e.1 ≠ move k a u (f e.1)).card ≤ P.card := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun e he => (mem_product.mp (p.sub (hb (mem_filter.mp he).1))).1
  · rintro ⟨x,y⟩ he ⟨x',y'⟩ he' (hx : x = x')
    subst x'
    obtain ⟨hxy,hne⟩ := mem_filter.mp he
    have hxy' := (mem_filter.mp he').1
    by_cases hyy : y = y'
    · rw [hyy]
    exact (hne (p.fit hg (hb hxy) (hb hxy') hyy
      (hy _ (mem_image_of_mem Prod.snd hxy)) (hy _ (mem_image_of_mem Prod.snd hxy')))).elim

end Directions.BandGap.Sift
