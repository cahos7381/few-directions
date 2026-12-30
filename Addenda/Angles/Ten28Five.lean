module

public import Addenda.Angles.Ten28Norm

/-!
# A sixth ordinate would force an odd reflection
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


theorem Sample.squared_ratio (s : Sample Y h a b c) (hs : Square h σ) (hn : 2 < Y.card)
    (hg : (test a b c (σ a) (σ b) (σ c)).Good) : σ (c/a) = (c/a)^2 := by
  let r := c/a
  have hr : r = c/a := rfl
  have hd : σ a ≠ 0 := by simpa using s.first
  have hi : IsIntegral ℤ r := hr.symm ▸ integral_axis s.first hd hg
  let H := test a b c (σ a) (σ b) (σ c)
  let z := σ r * H.s₅-H.s₁
  have hz : IsIntegral ℤ z := ((integral_move σ hi).mul hg.1).sub hg.2.2.2.1
  have he : (r^2-σ r)*a = 4*(σ a)*z := by
    unfold z H
    rw [hr,map_div₀]
    exact linear s.first hd
  have hb (τ : ℂ ≃+* ℂ) : ‖τ (r^2-σ r)‖ ≤ 2 := by
    rw [map_sub,map_pow,hr]
    apply (norm_sub_le ..).trans
    rw [norm_pow,s.conjugates hn τ,←RingAut.mul_apply,s.conjugates hn (τ*σ)]
    norm_num
  exact (sub_eq_zero.mp (no_defect (Nat.totient_pos.mpr s.odd.pos)
    s.first (s.period hs hn) hz he hb)).symm

theorem Sample.five (s : Sample Y h a b c) : Y.card ≤ 5 := by
  by_contra! hn
  obtain ⟨σ,hs⟩ := square s.odd
  have hd : σ a ≠ 0 := by simpa using s.first
  obtain ⟨hg,hk⟩ := Six.saturated _ s.odd.pos s.root (fun _ hy => s.tested hs hy) hn
  have he := s.squared_ratio hs (by omega) hg
  rw [constant s.first hd,←map_div₀,he,←pow_succ',←pow_mul] at hk
  have hq := s.symmetric ((by decide : Odd 3).mul s.odd) hk
  omega

end Directions.Ten28
