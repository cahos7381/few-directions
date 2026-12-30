module

public import Addenda.Incidence.TripleReduce

/-!
# Eight finite correction cases suffice for the complete polygon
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

def period (h : ℕ) := if 8 ∣ h then 0 else h.gcd 420

def table (k : ℕ) := if k = 0 then 0 else (tests (roots k) (Apex.edge k)).card

def correction (h : ℕ) := if 3 ∣ h then 4*(h-period h)/3 + table (period h) else 0

def value (h : ℕ) :=
  (h/2).choose 2 + (2*(h/4)).choose 2 + correction h - h/4

theorem period_le (hh : 0 < h) : period h ≤ h := by
  rw [period];split
  · exact Nat.zero_le _
  exact Nat.le_of_dvd hh (Nat.gcd_dvd_left ..)

set_option maxRecDepth 4096 in
theorem period_options (hv : Even h) (ht : 3 ∣ h) :
    period h ∈ ({0,6,12,30,42,60,84,210,420} : Finset ℕ) := by
  have hc : ∀ k : Fin 421, 2 ∣ (k:ℕ) → 3 ∣ (k:ℕ) → (k:ℕ) ∣ 420 →
      (k:ℕ) ∈ ({0,6,12,30,42,60,84,210,420} : Finset ℕ) := by decide +kernel
  rw [period];split
  · simp
  have hd := Nat.gcd_dvd_right h 420
  have hl := Nat.le_of_dvd (by decide : 0 < 420) hd
  exact hc ⟨_,Nat.lt_succ_of_le hl⟩ (even_iff_two_dvd.mp (divisor_even hv))
    (Nat.dvd_gcd ht (by decide)) hd

namespace Grid

variable (g : Grid O (roots h) u h)
include g

theorem reduce (he : ¬8 ∣ h) :
    (window (roots h) (code u)).card = h.gcd 420 ∧
    (remainder (window (roots h) (code u)) u).card = table (h.gcd 420) := by
  obtain ⟨z,hz,hp,hw⟩ := window_is_polygon g.pos g.even he g.old (fun _ hx => g.pair.axis_ne hx)
  have hn := unit_ne (roots_unit g.pos hz)
  have ht := Nat.gcd_pos_of_pos_left 420 g.pos
  rw [test_eq (B := window (roots h) (code u)) g.pair (by have := g.large;omega) (filter_subset ..),hw,rot_n hn,card_roots ht,hp,
    rot_count hn,table,ite_eq_right ht.ne']
  exact ⟨rfl,rfl⟩

theorem evaluated : (remainder (roots h) u).card = correction h := by
  rw [correction]
  split
  next ht =>
    rw [period];split
    next he =>
      have := g.full_eight he ht
      rw [table,ite_eq_left rfl];omega
    next he =>
      obtain ⟨hi,hj⟩ := g.reduce he
      have hf := g.complete ht (card_roots g.pos)
      have := Nat.le_of_dvd g.pos (Nat.gcd_dvd_left h 420)
      omega
  next ht =>
    rw [g.pair.no_remainder (by have := g.large;omega) g.pos (Subset.refl _) g.old
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ht),card_empty]

theorem result (ho : O \ roots h = {u,-u}) : count O 6 = value h := by
  have hf := g.full_formula ho
  rw [g.evaluated] at hf
  unfold value
  omega

end Grid

end Triple

end Trace

end Directions
