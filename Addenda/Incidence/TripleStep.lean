module

public import Addenda.Incidence.TripleResidue

/-!
# A quadratic quasipolynomial with period dividing 840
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

theorem cycle (h : ℕ) : period (h+840) = period h := by
  simp only [period,←Nat.dvd_add_iff_left (by decide : 8 ∣ 840)]
  have he : Nat.gcd (h+840) 420 = h.gcd 420 := Nat.gcd_add_mul_left_left 420 h 2
  rw [he]

theorem increment (hh : 0 < h) :
    correction (h+840) = correction h + if 3 ∣ h then 1120 else 0 := by
  have ht := period_le hh
  simp only [correction,cycle,←Nat.dvd_add_iff_left (by decide : 3 ∣ 840)]
  split <;> omega

theorem choose_step (n : ℕ) :
    (n+420).choose 2 = n.choose 2 + 420*n + 87990 := by
  have h₁ := Numeric.choose n
  have h₂ := Numeric.choose (n+420)
  nlinarith

theorem value_add (h : ℕ) :
    value h + h/4 = (h/2).choose 2 + (2*(h/4)).choose 2 + correction h := by
  have ht : h/4 ≤ (2*(h/4)).choose 2 := by
    have hn := Numeric.choose (2*(h/4))
    have hp : h/4 ≤ (h/4)^2 := Nat.le_self_pow (by decide) _
    nlinarith
  unfold value
  omega

theorem recurrence (hh : 0 < h) (he : Even h) :
    value (h+840) = value h + 420*h + (if 4 ∣ h then 175770 else 175350) +
      (if 3 ∣ h then 1120 else 0) := by
  have hx := value_add h
  have hy := value_add (h+840)
  rw [increment hh,show (h+840)/2=h/2+420 by omega,show 2*((h+840)/4)=2*(h/4)+420 by omega,
    choose_step,choose_step] at hy
  rw [Nat.even_iff] at he
  split <;> omega

theorem curvature (hh : 0 < h) (he : Even h) :
    value (h+1680) + value h = 2*value (h+840) + 352800 := by
  have ht := recurrence (h := h+840) (by omega) (he.add (by decide))
  simp only [←Nat.dvd_add_iff_left (by decide : 3 ∣ 840),←Nat.dvd_add_iff_left (by decide : 4 ∣ 840)] at ht
  rw [show h+1680=h+840+840 by omega,ht,recurrence hh he]
  omega

theorem twin_value (hv : Twin.Valid h u) (hl : 7 ≤ h) :
    count (Twin.config h u) 6 = value h := by
  have ht : Phase.UnitSet (roots h) := fun _ hx => roots_unit hv.pos hx
  have g : Grid (Twin.config h u) (roots h) u h :=
    ⟨figure_pair ht hv.general hv.nz hv.off,by rwa [card_roots hv.pos],hv.pos,hv.even,Subset.refl _,hv.axis⟩
  exact g.result (figure_out ht hv.off)

end Triple

end Trace

end Directions
