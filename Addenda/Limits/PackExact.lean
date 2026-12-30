module

public import Addenda.Limits.PackClosed
public import Addenda.Limits.PackCertificate

/-!
# Evaluation of the complete residue table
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
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

theorem checked : Checked := by
  have h₆ := (scan_eq spec_6).symm.trans scan_6
  have h₁₂ := (scan_eq spec_12).symm.trans scan_12
  have h₃₀ := (scan_eq spec_30).symm.trans scan_30
  have h₄₂ := (scan_eq spec_42).symm.trans scan_42
  have h₆₀ := (scan_eq spec_60).symm.trans scan_60
  exact ⟨h₆,h₁₂,h₃₀,h₄₂,h₆₀,Seven.large h₆ h₁₂ h₃₀ h₄₂ h₆₀⟩

theorem total (hh : 0 < h) (hv : Even h) : 12*(value h : ℤ) = twelve h :=
  checked.closed hh hv

theorem regular (hh : 0 < h) (hv : Even h) (ht : 3 ∣ h) :
    3*(correction h : ℤ) = 4*(h:ℤ) + bonus h := by
  rw [checked.correct hh hv,ite_eq_left ht]

end Packing
end Triple

end Trace

end Directions
