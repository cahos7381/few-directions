module

public import Addenda.Configurations.EraseKeys

/-!
# From the local correction to the count spectrum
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

def penalty (h k : ℕ) := h/2-1 + (if k = 0 then 0 else 2*(h/4)-2 + (k-1))

def decode (h k : ℕ) := value h - penalty h k

def spectrum (h : ℕ) := (candidates h).toFinset.image (decode h)

theorem key_decode (hv : Even h) (he : Eligible h e) : decode h (key h e) = result h e := by
  unfold key decode result penalty loss
  by_cases ht : e = 2
  · subst e
    have := (valid_keys hv).2.2 ((ready_iff (by decide)).mpr he)
    simp only [this,ite_true,add_zero]
  rw [ite_eq_right ht,ite_eq_right ht,ite_eq_right (by omega : 1 + residual h e ≠ 0)]
  omega

theorem enough (hh : 180 < h) : h+30 ≤ value h := by
  have h₁ := value_add h
  have h₂ := Numeric.choose (h/2)
  have ht : 90 ≤ h/2 := by omega
  have h₃ : 90*(h/2) ≤ (h/2)^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ ht
  omega

theorem injective (hh : 180 < h) (hv : Even h) :
    Set.InjOn (decode h) ↑(candidates h).toFinset := by
  intro i hi j hj he
  have hc (k) (hk : k ∈ (candidates h).toFinset) : k ≤ 29 :=
    of_decide_eq_true (List.all_eq_true.mp (valid_keys hv).2.1 k (List.mem_toFinset.mp hk))
  have h₁ := hc i hi
  have h₂ := hc j hj
  have h₃ := enough hh
  unfold decode penalty at he
  split_ifs at he <;> omega

theorem count_spectrum (hh : 180 < h) (hv : Even h) : (spectrum h).card = number h := by
  rw [spectrum,card_image_of_injOn (injective hh hv),←List.toFinset_dedup,
    List.toFinset_card_of_nodup (List.nodup_dedup _),(valid_keys hv).1]

theorem mem_spectrum (hh : 180 < h) (hv : Even h) :
    m ∈ spectrum h ↔ ∃ e, Eligible h e ∧ result h e = m := by
  rw [spectrum,mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨e,he,rfl⟩ := (listed_iff hh hv).mp (List.mem_toFinset.mp hk)
    exact ⟨e,he,(key_decode hv he).symm⟩
  rintro ⟨e,he,rfl⟩
  exact ⟨_,List.mem_toFinset.mpr (listed hv he),key_decode hv he⟩

end Deletion
end Triple

end Trace

end Directions
