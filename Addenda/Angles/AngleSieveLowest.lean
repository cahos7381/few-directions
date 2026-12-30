module

public import Addenda.Angles.AngleSieveTail

/-!
# The least denominator of a single rational table is primitive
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

theorem mod_joint (hh : ∀ i,(M:ℤ)∣(N:ℤ)*z i) :
    ∀ i,(M:ℤ)∣((N%M:ℕ):ℤ)*z i := by
  intro i
  have he : ((N%M:ℕ):ℤ)+(M:ℤ)*((N/M:ℕ):ℤ)=N := by exact_mod_cast Nat.mod_add_div N M
  have hc := hh i
  conv at hc => rhs;lhs;rw [←he]
  rw [add_mul] at hc
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).mp hc

theorem lowest (hz : onGrid a f M z) :
    ∃ N≤M,∃ v,onGrid a f N v ∧ primitive N v ∧ fractions M z=fractions N v := by
  have h : ∃ N, ∃ v,onGrid a f N v ∧ fractions M z=fractions N v := ⟨M,z,hz,rfl⟩
  let N := Nat.find h
  obtain ⟨v,hv,he⟩ := Nat.find_spec h
  refine ⟨N,Nat.find_min' h ⟨z,hz,rfl⟩,v,hv,?_,he⟩
  intro J hj
  by_contra hd
  have hp : 0<J%N := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd)
  obtain ⟨w,hw,hu⟩ := exact_fractions hv hp (mod_joint hj)
  have hl : N≤J%N := Nat.find_min' h ⟨w,hw,he.trans hu⟩
  exact (Nat.mod_lt _ hv.1).not_ge hl

end AngleSieve

end Directions
