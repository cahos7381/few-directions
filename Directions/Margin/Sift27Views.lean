module

public import Directions.Margin.Sift27Pins

/-!
# Signed scales and a general finite-record estimate for normalized displacements
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}

open Dilations

/-- Use a nonzero signed coordinate of the displacement, with an arbitrary value at zero. -/
def scale (u : ℂ) : ℝ := if u.re ≠ 0 then u.re else if u.im ≠ 0 then u.im else 1

theorem scale_ne (u : ℂ) : scale u ≠ 0 := by
  unfold scale
  split <;> first | assumption | split <;> first | assumption | exact one_ne_zero

theorem scale_mul (hu : u ≠ 0) (hk : k ≠ 0) :
    scale (k • u) = k * scale u := by
  by_cases hr : u.re ≠ 0
  · simp [scale,hr,mul_ne_zero hk hr]
  have hr' := not_not.mp hr
  have hi : u.im ≠ 0 := fun h => hu (Complex.ext (by simpa) (by simpa))
  simp [scale,hr',hi,mul_ne_zero hk hi]

def signed (s : ℂ → ℂ) (x : ℂ) := scale (s x - x)

theorem valid (P : Finset ℂ) (s : ℂ → ℂ) : Valid (signed s) P := fun _ _ => scale_ne _

theorem view_equal {s : ℂ → ℂ} {x' y' : ℂ} (hk : k ≠ 0) (hs : s x ≠ x)
    (h₁ : y'-x' = k • (y-x)) (h₂ : s x'-x' = k • (s x-x)) :
    view (signed s) (x',y') = view (signed s) (x,y) := by
  simp only [view,signed,h₁,h₂,scale_mul (sub_ne_zero.mpr hs) hk]
  rw [smul_smul,mul_inv_rev, mul_assoc, inv_mul_cancel₀ hk,mul_one]

section
variable {α β γ : Type*} {X : Finset α} {Q : Finset γ} {f : α → β}

theorem codebook (R : α → γ → Prop) (hc : ∀ x ∈ X, ∃ i ∈ Q, R x i)
    (hu : ∀ x ∈ X, ∀ y ∈ X, ∀ i ∈ Q, R x i → R y i → f x = f y) :
    (X.image f).card ≤ Q.card := by
  classical
  by_cases hQ : Q.Nonempty
  · let _ : Nonempty γ := ⟨hQ.choose⟩
    have hh (v) (hv : v ∈ X.image f) :
        ∃ i ∈ Q, ∃ x ∈ X, R x i ∧ f x = v := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨i,hi,hxi⟩ := hc x hx
      exact ⟨i,hi,x,hx,hxi,rfl⟩
    choose! g hmem hrep using hh
    refine card_le_card_of_injOn g (fun v hv => hmem v hv) ?_
    intro v hv w hw he
    obtain ⟨x,hx,h₁,h₂⟩ := hrep v hv
    obtain ⟨y,hy,h₃,h₄⟩ := hrep w hw
    exact h₂.symm.trans ((hu x hx y hy _ (hmem v hv) h₁ (he.symm ▸ h₃)).trans h₄)
  · have hX : X = ∅ := by
      by_contra h
      obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp h
      obtain ⟨i,hi,_⟩ := hc x hx
      exact hQ ⟨i,hi⟩
    simp [hX]
end

def viewLimit (K D : ℕ) := Progressions.limit (65536*K^10*D^5) + 1

theorem sparse_view {K D : ℕ} {E : Finset (ℂ × ℂ)} (hg : General P)
    (hn : viewLimit K D ≤ P.card) (he : E ⊆ P ×ˢ P) (s : ℂ → ℂ)
    (hc : (E.image (view (signed s))).card ≤ D * P.card) : K * E.card < P.card^2 := by
  by_contra! hm
  exact hc.not_gt (Progressions.distinct_vectors hg (valid P s) he hm
    (show Progressions.limit (65536*K^10*D^5) < P.card from hn))

end Directions.BandGap.Sift
