module

public import Addenda.Configurations.OrderWheel

/-!
# Chords visible from a real cyclotomic observation point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

theorem chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hr : conj p = p)
    (ho : ‖p‖ ≠ 1) (hxy : x ≠ y) (hm : fan p x = fan p y) :
    x+y-p-p*(x*y) = 0 := by
  have h := (rel_iff hx hy ho ho).mpr hm
  rw [rel,hr] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  linear_combination -h

theorem chord_collect (he : ∀ t : ℕ, t < 4 →
    x^(d*t+1)+y^(d*t+1)-p-p*(x^(d*t+1)*y^(d*t+1)) = 0) :
    (if x^d = 1 then x else 0) + (if y^d = 1 then y else 0) - p -
    (if x^d*y^d = 1 then p*(x*y) else 0) = 0 := by
  let a : Fin 4 → ℂ := ![x^d,y^d,1,x^d*y^d]
  let b : Fin 4 → ℂ := ![x,y,-p,-(p*(x*y))]
  have h := collect univ a b 1 (by
    intro t ht
    have hh := he t (by simpa using ht)
    rw [pow_succ,pow_succ,pow_mul,pow_mul] at hh
    rw [Fin.sum_univ_four]
    change x*(x^d)^t + y*(y^d)^t + (-p)*1^t + (-(p*(x*y)))*(x^d*y^d)^t = 0
    rw [mul_pow]
    linear_combination hh)
  rw [Fin.sum_univ_four] at h
  change (if x^d = 1 then x else 0) + (if y^d = 1 then y else 0) +
    (if (1:ℂ) = 1 then -p else 0) + (if x^d*y^d = 1 then -(p*(x*y)) else 0) = 0 at h
  simp only [ite_true] at h
  split_ifs at h ⊢ <;> linear_combination h

theorem chord_base (hy : ‖y‖ = 1) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hd : 2 ∣ d) (he : ∀ t : ℕ, t < 4 →
    x^(d*t+1)+y^(d*t+1)-p-p*(x^(d*t+1)*y^(d*t+1)) = 0) : x^d = 1 := by
  have hf := he 0 (by decide)
  simp only [mul_zero,zero_add,pow_one] at hf
  have hh := chord_collect he
  by_contra hxu
  rw [ite_eq_right hxu,zero_add] at hh
  by_cases hyv : y^d = 1
  · rw [hyv,mul_one] at hh
    simp only [ite_true,hxu,ite_false,sub_zero,sub_eq_zero] at hh
    exact ho (hh ▸ hy)
  rw [ite_eq_right hyv,zero_sub] at hh
  by_cases hxy : x^d*y^d = 1
  · rw [ite_eq_left hxy] at hh
    have hd' : x+y = 0 := by linear_combination hf-hh
    have ht : x^2 = 1 := by
      apply mul_left_cancel₀ hp
      linear_combination hh+p*x*hd'
    obtain ⟨k,rfl⟩ := hd
    exact hxu (by rw [pow_mul,ht,one_pow])
  rw [ite_eq_right hxy,sub_zero,neg_eq_zero] at hh
  exact hp hh


/-- A secant of the full torsion set through p already has its endpoints
in the base polygon. -/
theorem secant (hh : 6 ∣ h) (hz : z^h = 1) (hp : p ∈ ℚ⟮z⟯)
    (hr : conj p = p) (hp₀ : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hn : 0 < n) (hd : h ∣ n) (hx : x^n = 1) (hy : y^n = 1)
    (hne : x ≠ y) (hm : fan p x = fan p y) : x^h = 1 := by
  have ax := norm_eq_one_of_pow_eq_one hx hn.ne'
  have ay := norm_eq_one_of_pow_eq_one hy hn.ne'
  have he := chord ax ay hr ho hne hm
  have hs (r : ℕ) (hr : r.Prime) (hr' : r ≤ 4) : r ∣ h := by
    apply dvd_trans _ hh
    interval_cases r <;> revert hr <;> decide
  obtain ⟨c,hc,hc'⟩ := step hn hs
  apply lower hx hc
  have hd' := dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 6) hh) c
  apply chord_base ay hp₀ ho hd'
  intro t ht
  have hzn : z^n = 1 := by
    obtain ⟨l,rfl⟩ := hd
    rw [pow_mul,hz,one_pow]
  obtain ⟨f,hf,hg⟩ := lift_power hn (hc' t ht) hzn
    (by rw [pow_succ,pow_mul,pow_mul,hz,one_pow,one_pow,one_mul])
  have hp' : f p = p := by
    have h := hg p hp 1
    rwa [mul_one,hf _ (one_pow n),one_pow,mul_one] at h
  have hxy : (x*y)^n = 1 := by rw [mul_pow,hx,hy,mul_one]
  have hu := congrArg f he
  rwa [map_sub,map_sub,map_add,hf _ hx,hf _ hy,hp',hg _ hp,hf _ hxy,mul_pow,map_zero] at hu

end Conductor

end Directions
