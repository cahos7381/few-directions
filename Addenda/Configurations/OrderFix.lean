module

public import Addenda.Configurations.OrderMoments
public import Lift30.Background.Orders.TorsionSigns

/-!
# Cyclotomic descent relative to the field of the observations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

theorem fixed {f : ℂ →+ ℂ} (hz : ∀ t : ℂ, f (z*t) = z*f t) (hp : p ∈ ℚ⟮z⟯) :
    ∀ t : ℂ, f (p*t) = p*f t := by
  refine IntermediateField.adjoin_induction ℚ
    (motive := fun a _ => ∀ t : ℂ, f (a*t) = a*f t) ?_ ?_ ?_ ?_ ?_ hp
  · intro a ha
    rwa [Set.mem_singleton_iff.mp ha]
  · intro a t
    rw [←Algebra.smul_def,map_rat_smul,Algebra.smul_def]
  · intro a b _ _ ha hb t
    rw [add_mul,map_add,ha,hb,add_mul]
  · intro a _ ha t
    by_cases h : a = 0
    · simp [h]
    apply mul_left_cancel₀ h
    rw [←ha,mul_inv_cancel_left₀ h,mul_inv_cancel_left₀ h]
  intro a b _ _ ha hb t
  rw [mul_assoc,ha,hb,mul_assoc]

theorem lift_power (hn : 0 < n) (he : e.Coprime n)
    (hz : z^n = 1) (hz' : z^e = z) :
    ∃ f : ℂ →+ ℂ, (∀ t : ℂ, t^n = 1 → f t = t^e) ∧
      (∀ a ∈ ℚ⟮z⟯, ∀ t : ℂ, f (a*t) = a*f t) := by
  obtain ⟨f,hf,hg⟩ := transport hn he (one_ne_zero : (1:ℂ) ≠ 0)
  refine ⟨f,?_,fun a ha => fixed (f := f) (z := z) ?_ ha⟩
  · intro t ht
    simpa only [mul_one,hf] using hg t ((mem_roots hn).mpr ht) 1
  intro t
  rw [hg _ ((mem_roots hn).mpr hz),hz']

def realEq (p q x y : ℂ) : Prop :=
  -q*(x-conj x)+p*(y-conj y)+(x*conj y-conj x*y) = 0

theorem realEq_of_fan (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hp : conj p = p)
    (hq : conj q = q) (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1) (hm : fan p x = fan q y) :
    realEq p q x y := by
  have h := (rel_iff hx hy ho ho').mpr hm
  rw [rel,hp,hq] at h
  unfold realEq
  apply mul_left_cancel₀ (mul_ne_zero (unit_ne hx) (unit_ne hy))
  linear_combination -h + (q*y-y^2)*unit_conj hx + (x^2-p*x)*unit_conj hy

theorem realEq.power (heq : realEq p q x y) (hn : 0 < n) (he : e.Coprime n)
    (hz : z^n = 1) (hz' : z^e = z) (hp : p ∈ ℚ⟮z⟯) (hq : q ∈ ℚ⟮z⟯)
    (hx : x^n = 1) (hy : y^n = 1) : realEq p q (x^e) (y^e) := by
  obtain ⟨f,hf,hg⟩ := lift_power hn he hz hz'
  have h := congrArg f heq
  have hx' : (conj x)^n = 1 := by rw [←map_pow,hx,map_one]
  have hy' : (conj y)^n = 1 := by rw [←map_pow,hy,map_one]
  have h₁ : (x*conj y)^n = 1 := by rw [mul_pow,hx,hy',one_mul]
  have h₂ : (conj x*y)^n = 1 := by rw [mul_pow,hx',hy,one_mul]
  rw [map_add,map_add,neg_mul,map_neg,hg _ hq,hg _ hp,map_sub,map_sub,map_sub,
    hf _ hx,hf _ hx',hf _ hy,hf _ hy',hf _ h₁,hf _ h₂,map_zero,mul_pow,mul_pow] at h
  rwa [realEq,map_pow,map_pow,neg_mul]


theorem realEq.balance (hp : conj p = p) (hq : conj q = q)
    (he : ∀ t : ℕ, t < 6 → realEq p q (x^(d*t+1)) (y^(d*t+1))) :
    Balanced (x^d) (y^d) (x^d*conj (y^d)) (-q*x) (p*y) (x*conj y) := by
  apply Conductor.balance
  intro t ht
  have h := he t ht
  rw [realEq,pow_succ,pow_succ,pow_mul,pow_mul] at h
  simp only [pair,map_mul,map_neg,conj_conj,hp,hq,mul_pow,map_pow] at h ⊢
  linear_combination h

theorem small_primes (hh : 30 ∣ h) (r : ℕ) (hr : r.Prime) (hlt : r ≤ 6) : r ∣ h := by
  apply dvd_trans _ hh
  interval_cases r <;> revert hr <;> decide

theorem step_balance (hh : 30 ∣ h) (hz : z^h = 1) (hp : p ∈ ℚ⟮z⟯) (hq : q ∈ ℚ⟮z⟯)
    (hr : conj p = p) (hs : conj q = q) (heq : realEq p q x y)
    (hn : 0 < n) (hd : h ∣ n) (hx : x^n = 1) (hy : y^n = 1) :
    ∃ c : ℕ, c.Coprime n ∧
      Balanced (x^(h*c)) (y^(h*c)) (x^(h*c)*conj (y^(h*c))) (-q*x) (p*y) (x*conj y) := by
  obtain ⟨c,hc,hc'⟩ := step hn (small_primes hh)
  have hzn : z^n = 1 := by
    obtain ⟨l,rfl⟩ := hd
    rw [pow_mul,hz,one_pow]
  refine ⟨c,hc,realEq.balance hr hs (fun t ht =>
    heq.power hn (hc' t ht) hzn ?_ hp hq hx hy)⟩
  rw [pow_succ,pow_mul,pow_mul,hz,one_pow,one_pow,one_mul]

end Conductor

end Directions
