module

public import Addenda.Configurations.SevenTotal

/-!
# Size and residual count of each smaller polygon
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
namespace Seven

open Atoms Frequency

variable {φ : Mark → ℂ} {K : ℕ} {i j : Mark} {S T : Finset Mark}


def index (h k : ℕ) := if 2 ∣ h / h.gcd k then 0 else h.gcd k

theorem empty (hh : 0 < h) (he : 2 ∣ h / h.gcd k) (hp : p ∈ roots h)
    (hs : ∀ y ∈ roots h, y^2 ≠ p) : zone (roots h) p k = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro x hx hf
  have hz := unit_ne (roots_unit hh hx)
  have ht : p/x^2 ∈ roots h := by
    rw [div_eq_mul_inv,pow_two]
    exact mul_mem_roots hh hp (inv_mem_roots hh (mul_mem_roots hh hx hx))
  have hu : (p/x^2)^k = 1 := by
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hz))]
    exact Eq.symm hf
  have hg : (p/x^2)^(h.gcd k) = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ((mem_roots hh).mp ht)) (orderOf_dvd_of_pow_eq_one hu))
  obtain ⟨s,hs'⟩ := he
  have heq : 2*(s*h.gcd k) = h := by rw [←mul_assoc,←hs',Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  have hr : (p/x^2)^(s*h.gcd k) = 1 := by rw [mul_comm,pow_mul,hg,one_pow]
  obtain ⟨z,hz',he'⟩ := square_root (by omega) hr
  rw [heq] at hz'
  exact hs _ (mul_mem_roots hh hz' hx) (by rw [mul_pow,he',div_mul_cancel₀ _ (pow_ne_zero _ hz)])

theorem shrink_to (g : Grid O (roots h) u h) (hk : 0 < k) (he : Even k) :
    (zone (roots h) (code u) k).card = index h k ∧
    (remainder (zone (roots h) (code u) k) u).card = table (index h k) := by
  have hs : ∀ z ∈ roots h, z^2 ≠ code u := fun _ hz => g.pair.axis_ne hz
  rw [index]
  split
  next e =>
    rw [empty g.pos e g.old hs,remainder_empty,card_empty,card_empty,table,ite_eq_left rfl]
    exact ⟨rfl,rfl⟩
  next e =>
    have ho := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp e)
    have hn := Nat.gcd_pos_of_pos_left k g.pos
    have hv := even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp g.even) (even_iff_two_dvd.mp he))
    have hal := align hn hv ho (p := code u)
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] at hal
    obtain ⟨z,hz,hp⟩ := hal g.old hs
    have hw : zone (roots h) (code u) k = rotate z (roots (h.gcd k)) := descent hk g.pos ho hz hp
    have ht := unit_ne (roots_unit g.pos hz)
    rw [test_eq (B := zone (roots h) (code u) k) g.pair (by have := g.large;omega)
      (filter_subset ..),hw,rot_n ht,card_roots hn,hp,rot_count ht,table,ite_eq_right hn.ne']
    exact ⟨rfl,rfl⟩

end Seven
end Triple

end Trace

end Directions
