module

public import Addenda.Configurations.EraseRotate

/-!
# Exact degree at vertices in the two smaller polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

open Seven

def localFee (h e k : ℕ) := if e ∣ k then price (h.gcd k) e else 0

theorem options (he : Even h) (ht : 3 ∣ h) (hk : k = 6 ∨ k = 60 ∨ k = 42) :
    h.gcd k ∈ ({6,12,30,42,60} : Finset ℕ) := by
  have hx : ∀ n : Fin 61, 2 ∣ n.val → 3 ∣ n.val → n.val ∣ 60 ∨ n.val ∣ 42 →
      n.val ∈ ({6,12,30,42,60} : Finset ℕ) := by decide +kernel
  have h₁ : 2 ∣ k := by rcases hk with rfl|rfl|rfl <;> decide
  have h₂ : 3 ∣ k := by rcases hk with rfl|rfl|rfl <;> decide
  have h₃ : k ∣ 60 ∨ k ∣ 42 := by rcases hk with rfl|rfl|rfl <;> decide
  have h₄ := Nat.gcd_dvd_right h k
  have h₅ := Nat.le_of_dvd (show 0 < k by omega) h₄
  exact hx ⟨_,by omega⟩ (Nat.dvd_gcd (even_iff_two_dvd.mp he) h₁)
    (Nat.dvd_gcd ht h₂) (h₃.imp (dvd_trans h₄) (dvd_trans h₄))

theorem fee (g : Grid O (roots h) u h) (ht : 3 ∣ h) (hx : t ∈ roots h)
    (hk : k = 6 ∨ k = 60 ∨ k = 42) :
    (through (remainder (zone (roots h) (code u) k) u) t).card =
      localFee h (scale (code u) t) k := by
  rw [test_eq (B := zone (roots h) (code u) k) g.pair (by have := g.large;omega)
    (filter_subset ..),←degree,localFee]
  split
  next hd =>
    have hm : t ∈ zone (roots h) (code u) k :=
      mem_filter.mpr ⟨hx,(test_scale g.code_nz).mp hd⟩
    have hs : ∀ z ∈ roots h, z^2 ≠ code u := fun _ hz => g.pair.axis_ne hz
    have ho : Odd (h/h.gcd k) := by
      apply Nat.not_even_iff_odd.mp
      intro he
      rw [Seven.empty g.pos (even_iff_two_dvd.mp he) g.old hs] at hm
      exact notMem_empty _ hm
    have h₁ : 2 ∣ k := by rcases hk with rfl|rfl|rfl <;> decide
    have he := even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp g.even) h₁)
    have hal := align (Nat.gcd_pos_of_pos_left k g.pos) he ho (p := code u)
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] at hal
    obtain ⟨z,hz,hp⟩ := hal g.old hs
    have hw : zone (roots h) (code u) k = rotate z (roots (h.gcd k)) := descent (by omega) g.pos ho hz hp
    have hn := unit_ne (roots_unit g.pos hz)
    rw [hw] at hm ⊢
    obtain ⟨x,hsmall,rfl⟩ := mem_image.mp hm
    rw [hp,degree_eq hn,scale_rot hn]
    exact Deletion.small (options g.even ht hk) hsmall
  next hd =>
    exact degree_zero (fun e => hd ((test_scale g.code_nz).mpr (mem_filter.mp e).2))

end Deletion
end Triple

end Trace

end Directions
