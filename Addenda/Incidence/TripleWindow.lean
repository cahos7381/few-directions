module

public import Addenda.Incidence.TripleShapes

/-!
# A finite window closed under both parametrizations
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

variable {K : ℕ} {i j : Mark} {S T : Finset Mark} {f g : ℂ}

def window (A : Finset ℂ) (p : ℂ) := A.filter fun x => bounded x p 420

theorem window_cap (ha : 0 ∉ A) (p : ℂ) : (window A p).card ≤ 840 := by
  have hh : window A p = A.filter fun x => x^840 = p^420 := by
    ext x
    simp only [window,bounded,mem_filter,←pow_mul]
  rw [hh]
  exact fibres (by decide) ha _

theorem sat_pow (hx : x ∈ satellites a) : x^3 = a^3 := by
  simp only [satellites,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · rw [mul_pow,cube_pow,one_mul]
  rw [mul_pow,←pow_mul,mul_comm 2,pow_mul,cube_pow,one_pow,one_mul]

theorem tri_pow (hx : x ∈ triangle a) : x^3 = a^3 := by
  rcases mem_insert.mp hx with rfl|h
  · rfl
  exact sat_pow h

theorem bounded_cube (hd : 3 ∣ k) (ha : a^3 = x^3) : bounded a p k ↔ bounded x p k := by
  obtain ⟨m,rfl⟩ := hd
  unfold bounded
  rw [←pow_mul,←pow_mul,show 2*(3*m) = 3*(2*m) by ring,pow_mul a 3,pow_mul x 3,ha]

theorem bounded.spin (hf : bounded a p k) (hp : p ≠ 0) : bounded (spin p a) p k := by
  unfold bounded at *
  rw [Triple.spin,div_pow,neg_sq,←pow_mul,mul_comm 3,pow_mul,div_pow,←pow_mul,mul_comm 3,pow_mul,hf,
    div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hp)),←pow_mul p 2,mul_comm 2,pow_mul]
  ring

theorem bounded.invert (hf : bounded a p k) (ha : a ≠ 0) : bounded (p/a) p k := by
  unfold bounded at *
  rw [div_pow,div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ ha)),hf,←pow_mul,mul_comm 2,pow_mul]
  ring

theorem small_first (hd : 3 ∣ k) (hf : bounded a p k) (hp : p ≠ 0) : small (first p a) p k := by
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact hf.spin hp
  exact (bounded_cube hd (tri_pow h)).mpr hf

theorem small_second (hd : 3 ∣ k) (hf : bounded a p k) (hp : p ≠ 0) (ha : a ≠ 0) :
    small (second p a) p k := by
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact hf
  rcases mem_insert.mp h with rfl|h
  · exact hf.spin hp
  exact (bounded_cube hd (sat_pow h)).mpr (hf.invert ha)

end Triple

end Trace

end Directions
