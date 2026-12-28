module

public import Directions.Margin.Sift27Cross

/-!
# Summing all parallel configurations in a fixed direction codebook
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

structure Recorded (P : Finset ℂ) (E : Finset (ℂ × ℂ))
    (f g h : ℂ → ℂ) (Q : Finset Five) : Prop extends Parallel P E f g h where
  proper : ∀ {x y}, (x,y) ∈ E → f x + g x ≠ y + h y
  listed : ∀ {x y}, (x,y) ∈ E → corners (f x) (g x) y (h y) ∈ Q

theorem Recorded.record (p : Recorded P E f g h Q) (hg : General P)
    (hxy : (x,y) ∈ E) (hxy' : (x',y') ∈ E)
    (h₁ : h y - g x = k • (y-f x)) (h₂ : h y' - g x' = k • (y'-f x'))
    (he : corners (f x') (g x') y' (h y') = corners (f x) (g x) y (h y)) :
    view (signed h) (y',x') = view (signed h) (y,x) := by
  obtain ⟨t,ht,hf,hg',hh⟩ := cross_pin hg (p.frame hxy) (p.frame hxy') h₁ h₂
    (p.proper hxy) he
  apply view_equal ht (p.frame hxy).yz.symm _ hh
  rcases p.orient with he' | he'
  · simpa only [he'] using hf
  · simpa only [he'] using hg'

theorem Recorded.count (p : Recorded P E f g h Q) (hg : General P)
    (hsub : F ⊆ E) (hpar : ∀ x y, (x,y) ∈ F → h y - g x = k • (y-f x)) :
    ((F.image Prod.swap).image (view (signed h))).card ≤ Q.card := by
  let rel := fun (e : ℂ × ℂ) (v : Five) => corners (f e.2) (g e.2) e.1 (h e.1) = v
  refine codebook rel ?_ ?_
  · intro e he
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp he
    exact ⟨_,p.listed (hsub hxy),rfl⟩
  · intro e he e' he' v _ h₁ h₂
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp he
    obtain ⟨⟨x',y'⟩,hxy',rfl⟩ := mem_image.mp he'
    exact p.record hg (hsub hxy') (hsub hxy) (hpar _ _ hxy') (hpar _ _ hxy)
      (Eq.trans h₁ (Eq.symm h₂))

def pairLimit (K D : ℕ) := max (curveLimit (tripod K))
  (max (2 * tripod K) (viewLimit (2 * tripod K) D))

theorem Recorded.few (p : Recorded P E f g h Q) (hg : General P)
    (hp : 0 < P.card) (hm : (lines P).card ≤ 2*P.card) (hc : ¬Chief P 2)
    (hn : pairLimit K D₀ ≤ P.card) (hq : Q.card ≤ D₀ * P.card) :
    K*E.card < P.card^2 := by
  by_contra! hd
  obtain ⟨h₁,h₂,h₃⟩ := (show curveLimit (tripod K) ≤ P.card ∧
      2 * tripod K ≤ P.card ∧ viewLimit (2 * tripod K) D₀ ≤ P.card by
    simpa only [pairLimit,max_le_iff] using hn)
  obtain ⟨k,a,u,F,hF,hsize,hfit⟩ := p.extract hg hp hm hc h₁ h₂ hd
  have hpar (x y) (he : (x,y) ∈ F) : h y - g x = k • (y-f x) := by
    obtain ⟨hx,hy⟩ := hfit x y he
    rw [hy,hx,move_sub]
  have hf : F.image Prod.swap ⊆ P ×ˢ P := by
    intro e he
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp (p.sub (hF hxy))
    exact mem_product.mpr ⟨hy,hx⟩
  have hs := sparse_view hg h₃ hf h ((p.count hg hF hpar).trans hq)
  rw [card_image_of_injective _ Prod.swap_injective] at hs
  exact hsize.not_gt hs

end Directions.BandGap.Sift
