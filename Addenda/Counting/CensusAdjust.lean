module

public import Addenda.Counting.CensusHalf

/-!
# An exact correction on ten orders independent of polygon size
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

namespace Census
variable {r s l' : ℕ} {P Q : Finset ℂ} {D : Set (Finset ℂ)}

def small (h : ℕ) := (exceptional.filter (ready h)).toFinset

def fixedFee (h k : ℕ) : ℕ := if h%4=2 ∧ k=0 then 1 else 0

def difference (h k e : ℕ) : ℤ := (deposit (key h) k e : ℤ) - deposit (usual h) k e

def correction (h k : ℕ) : ℤ := (∑ e ∈ small h, difference h k e) + fixedFee h k

theorem mem_small : e ∈ small h ↔ e ∈ exceptional ∧ Eligible h e := by
  simp only [small,List.mem_toFinset,List.mem_filter]
  exact and_congr_right fun he => ready_iff (factors he).1

theorem local_sum (hh : 0 < h) (hv : Even h) (k : ℕ) :
    ∑ e ∈ small h, difference h k e = ∑ e ∈ allowed h, difference h k e := by
  refine sum_subset (fun e he => (mem_allowed hh hv).mpr (mem_small.mp he).2) ?_
  intro e he hn
  have hx := (mem_allowed hh hv).mp he
  have ha : active e := by
    by_contra hc
    exact hn (mem_small.mpr ⟨small_orders (hx.even hv) hc,hx⟩)
  have hk : key h e = usual h e := easy ha
  simp only [difference,deposit,hk,sub_self]

theorem decoded (hh : 180 < h) (hi : i ≤ 29) (hj : j ≤ 29) :
    decode h i = decode h j ↔ i = j := by
  have h₃ := enough hh
  refine ⟨fun he => ?_,by rintro rfl;rfl⟩
  unfold decode penalty at he
  split_ifs at he <;> omega

theorem marked (hh : 180 < h) (hv : Even h) (hk : k ≤ 29) :
    mass h (decode h k) = ∑ e ∈ allowed h, deposit (key h) k e := by
  have eq : orders h (decode h k) = (allowed h).filter (fun e => key h e = k) := by
    ext e
    rw [mem_orders (by omega),mem_filter,mem_allowed (by omega) hv]
    refine and_congr_right ?_
    intro he
    have hl := of_decide_eq_true (List.all_eq_true.mp (valid_keys hv).2.1 _ (listed hv he))
    rw [←key_decode hv he,decoded hh hl hk]
  rw [mass,eq,sum_filter]
  rfl

theorem charged (hh : 180 < h) (hk : k ≤ 29) :
    bump h (decode h k) = fixedFee h k := by
  by_cases hv : h%4=2
  · have he : Eligible h 2 := ⟨by decide,by omega,by rw [Nat.odd_iff];omega⟩
    have hx : result h 2 = decode h 0 := (key_decode (by rw [Nat.even_iff];omega) he).symm
    simp only [bump,fixedFee,hx,decoded hh (by decide : 0 ≤ 29) hk,eq_comm (a := 0) (b := k)]
  simp [bump,fixedFee,hv]


theorem adjusted (hh : 180 < h) (hv : Even h) (hk : k ≤ 29) :
    (↑(mass h (decode h k) + bump h (decode h k)) : ℤ) = base h k + correction h k := by
  rw [marked hh hv hk,charged hh hk,correction,local_sum (by omega) hv,←baseline (by omega) hv]
  unfold difference
  rw [sum_sub_distrib]
  push_cast
  ring

theorem final_count (hh : 180 < h) (hv : Even h) (hk : k ≤ 29) :
    2*((listClasses h (decode h k)).card : ℤ) =
      (factor h : ℤ)*(base h k + correction h k) := by
  rw [←adjusted hh hv hk]
  exact_mod_cast card_list hv (by omega) (decode h k)

end Census
end Deletion
end Triple

end Trace

end Directions
