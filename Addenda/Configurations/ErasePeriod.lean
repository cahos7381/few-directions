module

public import Addenda.Configurations.EraseSpectrum

/-!
# A different least period for the number of choices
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

theorem number_range (h : ℕ) : 1 ≤ number h ∧ number h ≤ 6 := by
  unfold number
  split_ifs <;> omega

theorem six (hv : Even h) : number h = 6 ↔ h%420 = 210 := by
  rw [Nat.even_iff] at hv
  unfold number
  split_ifs <;> omega

theorem periodic (h m : ℕ) : number (h+m*2520) = number h := by
  rw [←number_mod (h+m*2520),Nat.add_mul_mod_self_right,number_mod]

theorem least (hd : Even d) :
    (∃ n, ∀ h, n ≤ h → Even h → number (h+d) = number h) ↔ 2520 ∣ d := by
  constructor
  · rintro ⟨n,hn⟩
    have he (h : ℕ) (hv : Even h) : number (h+d) = number h := by
      have ht := hn (h+n*2520) (by omega) (hv.add (Even.mul_left (by decide) _))
      rwa [add_right_comm,periodic,periodic] at ht
    have h₁ := (six ((by decide : Even 210).add hd)).mp (by rw [he _ (by decide)];decide)
    have h₂ := he 0 (by decide)
    rw [zero_add,show number 0=2 by decide] at h₂
    have h₃ : 840 ∣ d := by
      unfold number at h₂
      split_ifs at h₂ <;> omega
    have h₄ := he 180 (by decide)
    rw [show number 180=5 by decide] at h₄
    unfold number at h₄
    split_ifs at h₄ <;> omega
  rintro ⟨m,rfl⟩
  exact ⟨0,fun h _ _ => by rw [mul_comm 2520,periodic]⟩

theorem least_spectrum (hd : Even d) :
    (∃ n, ∀ h, n ≤ h → Even h → (spectrum (h+d)).card = (spectrum h).card) ↔ 2520 ∣ d := by
  rw [←least hd]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n+181,fun h hh hv => ?_⟩
    rw [←count_spectrum (by omega) hv,←count_spectrum (by omega) (hv.add hd)]
    exact hn _ (by omega) hv
  rintro ⟨n,hn⟩
  refine ⟨n+181,fun h hh hv => ?_⟩
  rw [count_spectrum (by omega) (hv.add hd),count_spectrum (by omega) hv,hn _ (by omega) hv]

end Deletion
end Triple

end Trace

end Directions
