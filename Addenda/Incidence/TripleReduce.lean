module

public import Addenda.Incidence.TripleDivide

/-!
# The old-axis correction descends to the gcd with 420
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

theorem drop_two (hh : 0 < h) (ho : Odd (h/h.gcd k))
    (hx : x ∈ roots h) (hs : (x^2)^k = 1) : x ∈ roots (h.gcd k) := by
  have hn := Nat.gcd_pos_of_pos_left k hh
  have hp := (mem_roots hh).mp hx
  have ht : (x^2)^h = 1 := by rw [←pow_mul,mul_comm 2,pow_mul,hp,one_pow]
  have hd : (x^2)^(h.gcd k) = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ht) (orderOf_dvd_of_pow_eq_one hs))
  rw [←pow_mul,mul_comm 2,pow_mul,←one_pow 2] at hd
  refine (mem_roots hn).mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp hd).resolve_right ?_)
  intro he
  have hz := congrArg (fun t : ℂ => t^(h/h.gcd k)) he
  change (x^(h.gcd k))^(h/h.gcd k) = (-1:ℂ)^(h/h.gcd k) at hz
  rw [←pow_mul,mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left ..),hp,ho.neg_one_pow] at hz
  norm_num at hz

theorem descent (hk : 0 < k) (hh : 0 < h) (ho : Odd (h/h.gcd k))
    (hz : z ∈ roots h) (he : p = z^2*Apex.edge (h.gcd k)) :
    ((roots h).filter fun x => bounded x p k) = rotate z (roots (h.gcd k)) := by
  have hn := Nat.gcd_pos_of_pos_left k hh
  have hp : Apex.edge (h.gcd k)^k = 1 :=
    ((Apex.edge_root hn).pow_eq_one_iff_dvd _).mpr (Nat.gcd_dvd_right h k)
  have ht : p^k = (z^2)^k := by rw [he,mul_pow,hp,mul_one]
  have nz := unit_ne (roots_unit hh hz)
  ext x
  rw [mem_filter,bounded,ht,rotate,mem_image]
  constructor
  · rintro ⟨hx,hb⟩
    have hw : x/z ∈ roots h := by
      rw [div_eq_mul_inv]
      exact mul_mem_roots hh hx (inv_mem_roots hh hz)
    refine ⟨x/z,drop_two hh ho hw ?_,mul_div_cancel₀ _ nz⟩
    rw [div_pow,div_pow,hb,div_self (pow_ne_zero _ (pow_ne_zero _ nz))]
  rintro ⟨y,hy,rfl⟩
  refine ⟨mul_mem_roots hh hz (root_lift hh hn (Nat.gcd_dvd_left ..) hy),?_⟩
  have hm := (mem_roots hk).mp (root_lift hk hn (Nat.gcd_dvd_right ..) hy)
  rw [mul_pow,mul_pow,←pow_mul y,mul_comm 2 k,pow_mul,hm,one_pow,mul_one]

theorem window_is_polygon (hh : 0 < h) (hv : Even h) (he : ¬8 ∣ h)
    (hp : p ∈ roots h) (hs : ∀ z ∈ roots h, z^2 ≠ p) :
    ∃ z ∈ roots h, p = z^2 * Apex.edge (h.gcd 420) ∧
      window (roots h) p = rotate z (roots (h.gcd 420)) := by
  have ht := odd_quot hv he
  have hal := align (Nat.gcd_pos_of_pos_left 420 hh) (divisor_even hv) ht (p := p)
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] at hal
  obtain ⟨z,hz,he⟩ := hal hp hs
  exact ⟨z,hz,he,descent (by decide : 0 < 420) hh ht hz he⟩

end Triple

end Trace

end Directions
