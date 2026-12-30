module

public import Addenda.Angles.AngleSieveLine

/-!
# Height of a primitive integral tangent obtained from a small boundary model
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

theorem weak_bounds (hf : normalized a f) (hv : weakGrid a f N v) (i : ι) :
    0≤v i ∧ v i≤N := by
  have hb := hv.2.2 a a i a 0 (by decide) (by simpa [hf.1] using (hf.2 i).1)
  have ht := hv.2.2 i a a a 1 (by decide) (by simpa [hf.1] using (hf.2 i).2.le)
  rw [grid_le hv.1] at hb ht
  simp only [slack,rise,hv.2.1] at hb ht
  omega

theorem chord_bound (hf : normalized a f) (hz : onGrid a f M z)
    (hv : weakGrid a f N v) (i : ι) : |chord M N z v i|≤(M:ℤ)*N := by
  have ha := weak_bounds hf (N:=M) (v:=z)
    ⟨hz.1,hz.2.1,relaxed hz.2.2⟩ i
  have hb := weak_bounds hf hv i
  have hu := mul_le_mul_of_nonneg_left ha.2 (show 0≤(N:ℤ) by positivity)
  have hw := mul_le_mul_of_nonneg_left hb.2 (show 0≤(M:ℤ) by positivity)
  have hl := mul_nonneg (show 0≤(N:ℤ) by positivity) ha.1
  have hr := mul_nonneg (show 0≤(M:ℤ) by positivity) hb.1
  simp only [chord,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [abs_le]
  constructor <;> linarith

theorem chord_boundary (hz : onGrid a f M z) (hv : weakGrid a f N v) :
    tangent a f (chord M N z v) := by
  have he : chord M N z v=chord M (M+N) z (z+v) := by
    ext i
    simp only [chord,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add]
    ring
  rw [he]
  exact chord_tangent hz (hz.combine hv)

end AngleSieve

end Directions
