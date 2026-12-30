module

public import Addenda.Configurations.Witness
public import Addenda.Configurations.OrderExample
public import Addenda.Configurations.OrderRational

/-!
# Real cyclotomic observers and their common directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Directions.Torsion Conductor IntermediateField

variable {x y z p q : ℂ} {h : ℕ}

/-- Single-observer rigidity. -/
theorem direction_secant_order (hh : 6 ∣ h) (hz : z^h = 1) (hp : p ∈ ℚ⟮z⟯)
    (hr : conj p = p) (hp₀ : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hx : ∃ r : ℕ, 0 < r ∧ x^r = 1) (hy : ∃ s : ℕ, 0 < s ∧ y^s = 1)
    (hne : x ≠ y) (hm : fan p x = fan p y) : x^h = 1 ∧ y^h = 1 := by
  by_cases h0 : 0 < h
  · obtain ⟨r,hr',hx⟩ := hx
    obtain ⟨s,hs',hy⟩ := hy
    have hn := Nat.mul_pos h0 (Nat.mul_pos hr' hs')
    have ax : x^(h*(r*s)) = 1 := by rw [pow_mul',pow_mul,hx,one_pow,one_pow]
    have ay : y^(h*(r*s)) = 1 := by rw [pow_mul',mul_comm r s,pow_mul,hy,one_pow,one_pow]
    exact ⟨secant hh hz hp hr hp₀ ho hn (dvd_mul_right ..) ax ay hne hm,
      secant hh hz hp hr hp₀ ho hn (dvd_mul_right ..) ay ax (Ne.symm hne) hm.symm⟩
  simp [show h = 0 by omega]

/-- All matching ordered pairs lie on the triple polygon. The product of
their endpoints always lies on the base polygon. -/
theorem direction_fan_order (b : Base h p q)
    (hx : ∃ m : ℕ, 0 < m ∧ x^m = 1) (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1)
    (hm : fan p x = fan q y) :
    x^(3*h) = 1 ∧ y^(3*h) = 1 ∧ (x*y)^h = 1 ∧
    ((x^h = 1 ∧ y^h = 1) ∨ (x^h ≠ 1 ∧ y^h ≠ 1 ∧ y^3 = -(x*y)*(p+q*(x*y)))) := by
  rcases b.cut hx hy hm with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃,ht⟩
  · exact ⟨triple_pow h₁,triple_pow h₂,by rw [mul_pow,h₁,h₂,one_mul],Or.inl ⟨h₁,h₂⟩⟩
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [mul_pow] at h₃
  by_cases h : x^h = 1
  · rw [h,one_mul] at h₃
    exact Or.inl ⟨h,h₃⟩
  exact Or.inr ⟨h,fun he => h (by rwa [he,mul_one] at h₃),ht.cube⟩

theorem direction_fan_jump (b : Base h p q) :
    let m := (wheel 1 p ∩ wheel 1 q).ncard
    let r := ((roots h).image (fan p) ∩ (roots h).image (fan q)).card
    (wheel 1 p ∩ wheel 1 q).Finite ∧
    m = ((roots (3*h)).image (fan p) ∩ (roots (3*h)).image (fan q)).card ∧
    (m = r ∨ m = r + 6) ∧
    (m = r + 6 ↔ ∃ u : ℂ, u^h = 1 ∧ (-u*(p+q*u))^h = 1 ∧ (-u*(p+q*u))^(h/3) ≠ 1) := by
  refine ⟨b.wheels.1,b.wheels.2,?_,b.gate⟩
  rcases b.jump with hc|hc
  · exact Or.inl (b.count.trans (by rw [hc,add_zero];rfl))
  exact Or.inr (b.count.trans (by rw [hc];rfl))

theorem direction_fan_jump_sharp (hb : 12 ≤ h) (hd : 6 ∣ h) (hz : IsPrimitiveRoot z h) :
    let p := (z^3-conj (z^3))/(z-conj z)
    let q := (z^2-conj (z^2))/(z-conj z)
    Base h p q ∧ (wheel 1 p ∩ wheel 1 q).ncard =
      ((roots h).image (fan p) ∩ (roots h).image (fan q)).card + 6 := by
  simpa only [observe,diff,pow_one,common] using
    And.intro (obs_base hb hd hz) (six_example hb hd hz)

/-- The number is three exactly when some signed sum of the two coordinates
is one. In every other admissible rational case it is one. -/
theorem direction_fan_rational {a b : ℚ} (hp : a ≠ 0) (hq : b ≠ 0)
    (ho : a^2 ≠ 1) (ho' : b^2 ≠ 1) (hd : a^2 ≠ b^2) :
    let S := wheel 1 (a:ℂ) ∩ wheel 1 (b:ℂ)
    S.Finite ∧ S.ncard = if (a+b)^2 = 1 ∨ (a-b)^2 = 1 then 3 else 1 := by
  have h := rational_base hp hq ho ho' hd
  have hl : link (a:ℂ) (b:ℂ) ↔ (a+b)^2 = 1 ∨ (a-b)^2 = 1 := by
    unfold link
    norm_cast
  refine ⟨h.wheels.1,?_⟩
  rcases count_rational h with ⟨he,hn⟩|⟨he,ht⟩
  · rwa [ite_eq_right (mt hl.mpr hn)]
  rwa [ite_eq_left (hl.mp ht)]

end Directions
