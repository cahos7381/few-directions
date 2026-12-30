module

public import Addenda.Incidence.TripleRotate

/-!
# An odd quotient of polygon orders preserves the nonsquare axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

variable {e l' : ℕ}

theorem divisor_even (hh : Even h) : Even (h.gcd 420) :=
  even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp hh) (by decide))

theorem odd_quot (hh : Even h) (ho : ¬8 ∣ h) : Odd (h / h.gcd 420) := by
  have hd := divisor_even hh
  rw [←Nat.not_even_iff_odd]
  intro he
  have hc := Nat.div_mul_cancel (Nat.gcd_dvd_left h 420)
  have h₄ : 4 ∣ h := hc ▸ Nat.mul_dvd_mul (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp hd)
  have h₄' : 4 ∣ h.gcd 420 := Nat.dvd_gcd h₄ (by decide)
  exact ho (hc ▸ Nat.mul_dvd_mul (even_iff_two_dvd.mp he) h₄')

theorem root_lift (hh : 0 < h) (he : 0 < e) (hd : e ∣ h) (hx : x ∈ roots e) : x ∈ roots h := by
  rw [mem_roots hh]
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one ((mem_roots he).mp hx)).trans hd)

theorem square_root (he : 0 < e) (hp : p^e = 1) : ∃ z ∈ roots (2*e), z^2 = p := by
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨k,_,hk⟩ := (Apex.edge_root he).eq_pow_of_pow_eq_one hp
  exact ⟨_,Twin.edge_pow (by omega) k,by rw [←pow_mul,mul_comm k,pow_mul,Twin.square_edge he,hk]⟩

theorem half_axis (hh : 0 < e) (hp : p ∈ roots (2*e)) (hs : ∀ z ∈ roots (2*e), z^2 ≠ p) :
    p^e = -1 := by
  have ht : (p^e)^2 = (1 : ℂ)^2 := by
    rw [←pow_mul,mul_comm e,one_pow]
    exact (mem_roots (by omega)).mp hp
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp ht).resolve_left ?_
  intro he
  obtain ⟨y,hy,he⟩ := square_root hh he
  exact hs y hy he

theorem align (he : 0 < e) (hv : Even e) (hl : Odd l') (hp : p ∈ roots (l'*e))
    (hs : ∀ z ∈ roots (l'*e), z^2 ≠ p) :
    ∃ z ∈ roots (l'*e), p = z^2 * Apex.edge e := by
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp hv
  subst e
  have hu : 0 < k := by omega
  have hd := Phase.half_neg (Apex.edge_root he) hu
  have hf : l'*(2*k) = 2*(k*l') := by ring
  rw [hf] at hp hs ⊢
  have hb := Nat.mul_pos hu hl.pos
  have hn := half_axis hb hp hs
  have hx : (p/Apex.edge (2*k))^(k*l') = 1 := by
    rw [div_pow,hn,pow_mul,hd,hl.neg_one_pow,div_self (by norm_num)]
  obtain ⟨z,hz,hy⟩ := square_root hb hx
  exact ⟨z,hz,((eq_div_iff ((Apex.edge_root he).ne_zero he.ne')).mp hy).symm⟩

end Triple

end Trace

end Directions
