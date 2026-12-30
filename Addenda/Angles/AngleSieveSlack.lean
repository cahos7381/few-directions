module

public import Addenda.Results.JamisonLiveTable

/-!
# Integer margins for all comparisons on a circle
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

def rise (v : ι → ℤ) (i j k l : ι) : ℤ := v k + v l - v i - v j

def slack (N : ℕ) (z : ι → ℤ) (i j k l : ι) (t : ℤ) : ℤ :=
  rise z i j k l + t*N

theorem grid_le (hN : 0<N) :
    fractions N z i + fractions N z j ≤ fractions N z k + fractions N z l + t ↔
    0≤slack N z i j k l t := by
  have h : 0<(N:ℝ) := by exact_mod_cast hN
  unfold fractions slack rise
  field_simp
  norm_cast
  constructor <;> intro hh <;> linarith

theorem grid_lt (hN : 0<N) :
    fractions N z i + fractions N z j < fractions N z k + fractions N z l + t ↔
    0<slack N z i j k l t := by
  have h : 0<(N:ℝ) := by exact_mod_cast hN
  unfold fractions slack rise
  field_simp
  norm_cast
  constructor <;> intro hh <;> linarith

theorem sign_le (hg : onGrid a f N z) (ht : |t|≤2) :
    f i + f j ≤ f k + f l + t ↔ 0≤slack N z i j k l t :=
  (hg.2.2 i j k l t ht).trans (grid_le hg.1)

theorem sign_lt (hg : onGrid a f N z) (ht : |t|≤2) :
    f i + f j < f k + f l + t ↔ 0<slack N z i j k l t :=
  (hg.2.2.lt i j k l t ht).trans (grid_lt hg.1)

theorem sign_eq (hg : onGrid a f N z) (ht : |t|≤2)
    (he : f i + f j = f k + f l + t) : slack N z i j k l t=0 := by
  exact le_antisymm (not_lt.mp (fun h => he.not_lt ((sign_lt hg ht).mpr h)))
    ((sign_le hg ht).mp he.le)

end AngleSieve

end Directions
