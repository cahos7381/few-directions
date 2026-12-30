module

public import Addenda.Angles.Ten28Small

/-!
# Uniqueness and reality for every conjugate of the interpolating coefficients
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


theorem pair_equal (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y)
    (he : slot a b c x = slot d e f x) (hf : slot a b c y = slot d e f y) :
    (a-d)*x*y = c-f := by
  unfold slot at he hf
  field_simp at he hf
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination y*he-x*hf

theorem unique (hu : 2 < Y.card) (hn : ∀ y ∈ Y, y ≠ 0)
    (he : ∀ y ∈ Y, slot a b c y = slot d e f y) : a = d := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hu
  have hl := pair_equal (hn x hx) (hn y hy) hxy (he x hx) (he y hy)
  have hr := pair_equal (hn x hx) (hn z hz) hxz (he x hx) (he z hz)
  have hh : (a-d)*x*(y-z) = 0 := by linear_combination hl-hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hyz))).resolve_right (hn x hx))

theorem move_slot (τ : ℂ ≃+* ℂ) (a b c y : ℂ) :
    τ (slot a b c y) = slot (τ a) (τ b) (τ c) (τ y) := by
  rw [slot,slot,map_add,map_add,map_mul,map_div₀]

theorem move_tr (τ : ℂ ≃+* ℂ) (x : ℂ) : τ (tr x) = tr (τ x) := by
  rw [tr,tr,map_add,map_inv₀]

theorem Sample.period (s : Sample Y h a b c) (hs : Square h σ) (hn : 2 < Y.card) :
    (σ^h.totient) a = a := by
  let τ := σ^h.totient
  apply unique hn (fun _ hy => s.ne hy) (b:=τ b) (c:=τ c) (e:=b) (f:=c)
  intro y hy
  obtain ⟨x,hx,he⟩ := s.data y hy
  have hf := congrArg τ he
  rw [map_mul,map_sub,map_ofNat,move_tr,move_slot,show τ x = x from reset s.odd hs hx,
    show τ y = y from reset s.odd hs (s.root y hy),map_one] at hf
  exact mul_left_cancel₀ (left_ne_zero_of_mul (he.trans_ne one_ne_zero)) (hf.trans he.symm)

theorem conjugate_slot (ho : Odd h) (hx : x^h = 1) (hy : y^h = 1)
    (he : (2-tr x)*slot a b c y = 1) :
    slot a b c y = slot (conj c) (conj b) (conj a) y := by
  have hf := congrArg (conj : ℂ → ℂ) he
  rw [map_mul,map_sub,map_ofNat,tr_real ho hx,map_one] at hf
  have hg : conj (slot a b c y) = slot (conj c) (conj b) (conj a) y := by
    rw [slot,slot,map_add,map_add,map_mul,map_div₀,←Complex.inv_eq_conj
      (norm_eq_one_of_pow_eq_one hy ho.pos.ne'),div_inv_eq_mul,div_eq_mul_inv]
    ring
  rw [hg] at hf
  exact mul_left_cancel₀ (left_ne_zero_of_mul (he.trans_ne one_ne_zero)) (he.trans hf.symm)

end Directions.Ten28
