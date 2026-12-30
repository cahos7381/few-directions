module

public import Addenda.Configurations.EraseList

/-!
# Reduction to residues modulo 2520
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

theorem fee_mod (h e k : ℕ) (hk : k ∣ 2520) : localFee (h%2520) e k = localFee h e k := by
  have he : (h%2520).gcd k = h.gcd k := by
    rw [Nat.gcd_comm,Nat.gcd_rec k,Nat.mod_mod_of_dvd _ hk,←Nat.gcd_rec,Nat.gcd_comm]
  rw [localFee,he,localFee]

theorem spin_mod (ht : 3 ∣ h) (he : e ∈ exceptional) :
    hasSpin (h%2520) e ↔ hasSpin h e := by
  have ht' := (Nat.dvd_mod_iff (by decide : 3 ∣ 2520)).mpr ht
  simp only [hasSpin,Nat.dvd_div_iff_mul_dvd ht',Nat.dvd_div_iff_mul_dvd ht,
    Nat.dvd_mod_iff (factors he).2.2.2]

theorem residual_mod (he : e ∈ exceptional) (h : ℕ) :
    residual (h%2520) e = residual h e := by
  simp only [residual,Nat.dvd_mod_iff (by decide : 3 ∣ 2520),
    fee_mod h e 60 (by decide),fee_mod h e 42 (by decide)]
  split
  next ht => simp only [spin_mod ht he]
  rfl

theorem candidates_mod (h : ℕ) : candidates (h%2520) = candidates h := by
  have hf : exceptional.filter (ready (h%2520)) = exceptional.filter (ready h) := by
    apply List.filter_congr
    intro e he
    simp only [ready,Nat.dvd_mod_iff (factors he).2.1,Nat.dvd_mod_iff (factors he).2.2.1]
  simp only [candidates,hf,Nat.dvd_mod_iff (by decide : 3 ∣ 2520)]
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [key,residual_mod (List.mem_filter.mp he).1]

theorem number_mod (h : ℕ) : number (h%2520) = number h := by
  simp only [number,Nat.dvd_mod_iff (by decide : 3 ∣ 2520),Nat.dvd_mod_iff (by decide : 4 ∣ 2520),
    Nat.dvd_mod_iff (by decide : 5 ∣ 2520),Nat.dvd_mod_iff (by decide : 7 ∣ 2520),
    Nat.dvd_mod_iff (by decide : 8 ∣ 2520),Nat.dvd_mod_iff (by decide : 9 ∣ 2520),
    Nat.dvd_mod_iff (by decide : 45 ∣ 2520)]

end Deletion
end Triple

end Trace

end Directions
