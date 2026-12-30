module

public import Addenda.Configurations.EraseFinite

/-!
# Every candidate comes from a vertex and every vertex gives a candidate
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

theorem easy (ha : active e) : key h e =
    if 3 ∣ h then (if e ∣ h/3 then 9 else 5) else 1 := by
  have h₀ : e ≠ 2 := fun he => ha.1 (he ▸ (by decide : 2 ∣ 60))
  have h₁ : ¬e ∣ 20 := fun he => ha.1 (he.trans (by decide))
  have h₂ : ¬e ∣ 14 := fun he => ha.2 (he.trans (by decide))
  simp only [key,ite_eq_right h₀,residual,ite_eq_left ha,localFee,ite_eq_right ha.1,ite_eq_right ha.2,
    hasSpin,h₁,h₂,not_false_eq_true,and_true]
  split_ifs <;> rfl

theorem listed (hv : Even h) (he : Eligible h e) : key h e ∈ candidates h := by
  rw [candidates,List.mem_append]
  by_cases ha : active e
  · left
    rw [easy ha]
    split_ifs <;> decide
  right
  exact List.mem_map.mpr ⟨e,List.mem_filter.mpr
    ⟨small_orders (he.even hv) ha,(ready_iff he.1).mpr he⟩,rfl⟩

theorem far (he : 60 < e) : active e := by
  exact ⟨fun ht => by have := Nat.le_of_dvd (by decide : 0 < 60) ht;omega,
    fun ht => by have := Nat.le_of_dvd (by decide : 0 < 42) ht;omega⟩

theorem outer (hh : 180 < h) : Eligible h h ∧ key h h = if 3 ∣ h then 5 else 1 := by
  have hn : 0 < h := by omega
  have he : ¬h ∣ h/3 := fun hd => by have := Nat.le_of_dvd (by omega : 0 < h/3) hd;omega
  exact ⟨⟨hn,dvd_refl _,by rw [Nat.div_self hn];decide⟩,
    by rw [easy (far (by omega : 60 < h)),ite_eq_right he]⟩

theorem third (hh : 180 < h) (ht : 3 ∣ h) : Eligible h (h/3) ∧ key h (h/3) = 9 := by
  have hd : 3*(h/3) = h := Nat.mul_div_cancel' ht
  have hn : 0 < h/3 := by omega
  have he : h/(h/3) = 3 := by
    conv_lhs => lhs;rw [←hd]
    exact Nat.mul_div_cancel _ hn
  exact ⟨⟨hn,⟨3,by omega⟩,by rw [he];decide⟩,
    by rw [easy (far (by omega : 60 < h/3)),ite_eq_left ht,ite_eq_left (dvd_refl _)]⟩

theorem listed_iff (hh : 180 < h) (hv : Even h) :
    k ∈ candidates h ↔ ∃ e, Eligible h e ∧ key h e = k := by
  refine ⟨?_,fun ⟨e,he,hk⟩ => hk ▸ listed hv he⟩
  rw [candidates,List.mem_append]
  rintro (hx|hx)
  · obtain ⟨h₁,h₂⟩ := outer hh
    split at hx
    next ht =>
      rw [ite_eq_left ht] at h₂
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact ⟨h,h₁,h₂⟩
      exact ⟨h/3,third hh ht⟩
    next ht =>
      rw [ite_eq_right ht] at h₂
      simp only [List.mem_singleton] at hx
      exact ⟨h,h₁,h₂.trans hx.symm⟩
  obtain ⟨e,he,hk⟩ := List.mem_map.mp hx
  obtain ⟨he,hr⟩ := List.mem_filter.mp he
  exact ⟨e,(ready_iff (factors he).1).mp hr,hk⟩

end Deletion
end Triple

end Trace

end Directions
