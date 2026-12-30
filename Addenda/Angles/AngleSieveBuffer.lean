module

public import Addenda.Angles.AngleSieveMotion

/-!
# Reserving whole margins before passing to a primitive point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {h H T L : ℕ} {c : ℤ} {φ : Form ι}

def buffer (z v : ι → ℤ) (m : ℕ) := v + (m:ℤ) • z

theorem sum_slack : slack (K+m*M) (buffer z v m+(h:ℤ) • w) i j k l t =
    slack K v i j k l t + (m:ℤ)*slack M z i j k l t + (h:ℤ)*rise w i j k l := by
  simp only [slack,rise,buffer,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_mul]
  ring

theorem buffer_sign {x y r : ℤ} {a b : ℝ}
    (hx : a≤b ↔ 0≤x) (hx' : a<b ↔ 0<x)
    (hy : a≤b ↔ 0≤y) (hy' : a<b ↔ 0<y) (he : a=b → r=0) (hr : |r|≤(m:ℤ)) :
    a≤b ↔ 0≤x+(m:ℤ)*y+r := by
  rw [abs_le] at hr
  rcases lt_trichotomy a b with h|h|h
  · have hu := hx'.mp h
    have hv := hy'.mp h
    have hw := mul_le_mul_of_nonneg_left (show 1≤y by omega) (show 0≤(m:ℤ) by positivity)
    exact iff_of_true h.le (by linarith)
  · have hu := hx.mp h.le
    have hv := hy.mp h.le
    rw [he h,add_zero]
    exact iff_of_true h.le (add_nonneg hu (mul_nonneg (by positivity) hv))
  have hu := not_le.mp (mt hx.mpr h.not_ge)
  have hv := not_le.mp (mt hy.mpr h.not_ge)
  have hw := mul_le_mul_of_nonneg_left (show y≤ -1 by omega) (show 0≤(m:ℤ) by positivity)
  exact iff_of_false h.not_ge (by linarith)

theorem buffered (hz : onGrid a f M z) (hv : onGrid a f K v)
    (ht : tangent a f w) (hl : limited w b) (hh : h*b≤m) :
    onGrid a f (K+m*M) (buffer z v m+(h:ℤ) • w) := by
  refine ⟨Nat.add_pos_left hv.1 _,by simp [buffer,hv.2.1,hz.2.1,ht.1],?_⟩
  intro i j k l t hu
  rw [grid_le (Nat.add_pos_left hv.1 _),sum_slack]
  apply buffer_sign (sign_le hv hu) (sign_lt hv hu) (sign_le hz hu) (sign_lt hz hu)
  · intro he;rw [ht.2 i j k l t hu he,mul_zero]
  rw [abs_mul,abs_of_nonneg (show 0≤(h:ℤ) by positivity)]
  exact (mul_le_mul_of_nonneg_left (hl i j k l) (by positivity)).trans (by exact_mod_cast hh)

end AngleSieve

end Directions
