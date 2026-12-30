module

public import Addenda.Incidence.QuartLimit

/-!
# Simultaneous bounds for all the other finite values
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}

def others (n : ℕ) := pool n \ standard n

theorem partition (hn : 55002 ≤ n) (hv : Even n) :
    (pool n).ncard = (standard n).ncard + (others n).ncard := by
  have h := (standard_mem hn).2
  have hf := (upper hn hv).1
  rw [others,Set.ncard_sdiff h (standard_mem hn).1,Nat.add_sub_of_le (Set.ncard_le_ncard h hf)]

theorem rare (hn : 55002 ≤ n) (hv : Even n) :
    4*(others n).ncard ≤ (n-2).choose 3*cost (n-2) + 252*((n+18)^3*2^19) := by
  obtain ⟨_,_,hl,hu⟩ := bounds hn hv
  have ht := partition hn hv
  omega

theorem among (hw : m ≠ floorCount (n-2)) (ht : m ≠ Triple.value (n-2))
    (hm : m ≠ target (n-2)) (hn : 55002 ≤ n) :
    Spectrum.classes n 4 m ⊆ others n := by
  have hf : (Spectrum.classes n 4 m).Finite :=
    Spectrum.finite hn (by decide) (by simp [allowed,highLow,hw,ht])
  intro D hD
  refine ⟨⟨m,hD,hf⟩,?_⟩
  rintro ⟨P,A,_,_,_,_,_,_,_,he,rfl⟩
  obtain ⟨Q,B,_,_,_,_,_,_,_,ht,ha⟩ := hD
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp ha
  apply hm
  rw [←he,←ht,←hF,count_affine]

theorem majority (hn : 2*10^18 ≤ n) (hv : Even n) :
    (others n).ncard < (standard n).ncard := by
  have hh : 55002 ≤ n := by omega
  obtain ⟨hl,hu⟩ := errors hh hv
  have ht := partition hh hv
  have hs : (2*10^18)*n^3 ≤ n^4 := by
    rw [pow_succ n 3,mul_comm (n^3) n]
    exact Nat.mul_le_mul_right _ hn
  have hp : 0 < n^3 := Nat.pow_pos (by omega)
  unfold constant at hl hu
  omega

end Quartic

end Trace

end Directions
