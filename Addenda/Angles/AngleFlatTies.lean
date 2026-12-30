module

public import Addenda.Results.JamisonMeshPeriod

/-!
# Integral solutions of the pair-sum equalities with no inequalities imposed
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}

def tied (a : ι) (f : ι → ℝ) (N : ℕ) (z : ι → ℤ) :=
  z a=0 ∧ ∀ i j k l (t : ℤ), |t|≤2 → f i+f j=f k+f l+t → slack N z i j k l t=0

theorem from_grid (hz : onGrid a f N z) : tied a f N z :=
  ⟨hz.2.1,fun _ _ _ _ _ ht => sign_eq hz ht⟩

theorem remove (hv : tied a f (M+N) v) (hz : tied a f M z) : tied a f N (v-z) := by
  refine ⟨by simp [hv.1,hz.1],?_⟩
  intro i j k l t ht he
  have hb := hv.2 i j k l t ht he
  have hu := hz.2 i j k l t ht he
  simp only [slack,rise,Pi.sub_apply,Nat.cast_add] at hb hu ⊢
  linarith

theorem times (hz : tied a f N z) (b : ℕ) : tied a f (N*b) ((b:ℤ) • z) := by
  refine ⟨by simp [hz.1],?_⟩
  intro i j k l t ht he
  rw [show slack (N*b) ((b:ℤ) • z) i j k l t=(b:ℤ)*slack N z i j k l t by
    simp only [slack,rise,Pi.smul_apply,smul_eq_mul,Nat.cast_mul]
    ring,hz.2 i j k l t ht he,mul_zero]

theorem finite_size [Fintype ι] (a : ι) (z : ι → ℤ) :
    ∃ b : ℕ, ∀ i, |z i|≤(b:ℤ) := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => (z j).natAbs) ⟨a,mem_univ _⟩
  refine ⟨(z i).natAbs,fun j => ?_⟩
  rw [←Int.natCast_natAbs]
  exact_mod_cast hi j (mem_univ _)

theorem slack_bound (hb : ∀ i,|z i|≤(b:ℤ)) (ht : |t|≤2) (N : ℕ) (i j k l : ι) :
    |slack N z i j k l t|≤((4*b+2*N:ℕ):ℤ) := by
  rw [slack,rise,abs_le]
  have ht' := abs_le.mp ht
  push_cast
  constructor <;> linarith [abs_le.mp (hb i),abs_le.mp (hb j),abs_le.mp (hb k),
    abs_le.mp (hb l),mul_le_mul_of_nonneg_right ht'.1 (show 0≤(N:ℤ) by positivity),
    mul_le_mul_of_nonneg_right ht'.2 (show 0≤(N:ℤ) by positivity)]

end AngleFlat

end Directions
