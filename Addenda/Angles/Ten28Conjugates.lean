module

public import Addenda.Angles.Ten28Interpolation

/-!
# Absolute value of every conjugate of the reflection ratio
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}
variable {x y k : ℂ} {Y : Finset ℂ}


theorem move_root (τ : ℂ ≃+* ℂ) (hz : z^h = 1) : (τ z)^h = 1 := by
  rw [←map_pow,hz,map_one]

theorem Sample.conjugates (s : Sample Y h a b c) (hn : 2 < Y.card) (τ : ℂ ≃+* ℂ) :
    ‖τ (c/a)‖ = 1 := by
  have hg : 2 < (Y.image τ).card := by rwa [card_image_of_injective _ τ.injective]
  have hm : ∀ y ∈ Y.image τ, y ≠ 0 := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact root_ne s.odd (move_root τ (s.root y hy))
  have he : τ a = conj (τ c) := by
    apply unique hg hm (b := τ b) (c := τ c) (e := conj (τ b)) (f := conj (τ a))
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx,hf⟩ := s.data y hy
    apply conjugate_slot s.odd (move_root τ hx) (move_root τ (s.root y hy))
    rw [←move_slot,←move_tr,←show τ 2 = 2 from map_ofNat _ _,←map_sub,←map_mul,hf,map_one]
  rw [map_div₀,he,norm_div,norm_conj,div_self]
  exact norm_ne_zero_iff.mpr (by simpa using s.last)

def orbit (σ : ℂ ≃+* ℂ) (z : ℂ) (n : ℕ) := ∏ i ∈ range n, (σ^i) z

theorem orbit_integral (σ : ℂ ≃+* ℂ) (hi : IsIntegral ℤ z) (n : ℕ) :
    IsIntegral ℤ (orbit σ z n) :=
  IsIntegral.prod _ (fun _ _ => integral_move _ hi)

theorem orbit_ne (σ : ℂ ≃+* ℂ) (hz : z ≠ 0) (n : ℕ) : orbit σ z n ≠ 0 := by
  unfold orbit
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact ((σ^i).injective.ne hz).trans_eq (map_zero _)

end Directions.Ten28
