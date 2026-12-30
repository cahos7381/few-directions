module

public import Addenda.Incidence.Trine4Sharp
public import Addenda.Incidence.Trine4Table

/-!
# Small explicit triples in every square class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

open Apex

def pattern (h j d : ℕ) : Finset ℂ := {edge h^j,edge h^(j+d),edge h^(j+17*d)}

theorem relation (hz : z ≠ 0) (j d : ℕ) (a b c : ℤ) (hs : a+b+c=0) :
    (z^j)^a * ((z^(j+d))^b * (z^(j+17*d))^c) =
    (z^d)^(b+17*c) := by
  simp only [←zpow_natCast,←zpow_mul,←zpow_add₀ hz,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  linear_combination (j:ℤ)*hs

theorem decode (hm : 272 < orderOf (z^conductor))
    (a b c : ℤ) (ha : a+b+c=0) (hb : -16 ≤ a ∧ a ≤ 16)
    (hc : -16 ≤ b ∧ b ≤ 16) (hd : -16 ≤ c ∧ c ≤ 16)
    (he : (z^(b+17*c))^conductor=1) : a=0 ∧ b=0 ∧ c=0 := by
  rw [←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast] at he
  have ht := (IsPrimitiveRoot.orderOf _).zpow_eq_one_iff_dvd _ |>.mp he
  have hn := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (by omega)
  omega

theorem order_bound (hh : 272<h/h.gcd (2*conductor)) (hd : d=1 ∨ d=2) :
    272 < orderOf ((edge h^d)^conductor) := by
  have ht := Nat.div_le_self h (h.gcd (2*conductor))
  have hr := edge_root (show 0<h by omega)
  have hz : d*conductor ≠ 0 := by unfold conductor;omega
  rw [←pow_mul,orderOf_pow' _ hz,←hr.eq_orderOf]
  have hs : h.gcd (d*conductor) ∣ h.gcd (2*conductor) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans
      (Nat.mul_dvd_mul_right (by rcases hd with rfl|rfl <;> decide : d ∣ 2) conductor))
  exact hh.trans_le (Nat.div_le_div_left
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hs) (Nat.gcd_pos_of_pos_left _ (by omega)))


theorem criteria (hk : 272<(2*k)/(2*k).gcd (2*conductor)) (hj : j≤1) (hd : d=1 ∨ d=2) :
    TripleSet (2*k) (pattern (2*k) j d) ∧
    ((pattern (2*k) j d) ∩ roots k).card =
      (if Even j then 1 else 0) + ((if Even (j+d) then 1 else 0) + if Even (j+17*d) then 1 else 0) := by
  have hi := Nat.div_le_self (2*k) ((2*k).gcd (2*conductor))
  have hp : 0 < 2*k := by omega
  have hr := edge_root hp
  let z := edge (2*k)
  have hv (a b : ℕ) (ha : a < 2*k) (hb : b < 2*k) (hn : a ≠ b) : z^a ≠ z^b :=
    fun e => hn (hr.pow_inj ha hb e)
  have h₁ := hv j (j+d) (by omega) (by omega) (by omega)
  have h₂ := hv j (j+17*d) (by omega) (by omega) (by omega)
  have h₃ := hv (j+d) (j+17*d) (by omega) (by omega) (by omega)
  have ht : pattern (2*k) j d = {z^j,z^(j+d),z^(j+17*d)} := rfl
  have hs : pattern (2*k) j d ⊆ roots (2*k) := insert_subset (Twin.edge_pow hp _)
    (insert_subset (Twin.edge_pow hp _) (singleton_subset_iff.mpr (Twin.edge_pow hp _)))
  refine ⟨⟨hp,even_two_mul _,hs,?_⟩,?_⟩
  · rw [ht]
    refine ⟨by simp [h₁,h₂,h₃],?_⟩
    intro e hb hr' he
    simp [h₁,h₂,h₃] at hr' he
    rw [relation (hr.ne_zero (by omega)) j d _ _ _ (by rw [add_assoc];exact hr')] at he
    obtain ⟨ha,hb,hc⟩ := decode (order_bound hk hd) _ _ _ (by rw [add_assoc];exact hr')
      (hb (z^j) (by simp)) (hb (z^(j+d)) (by simp)) (hb (z^(j+17*d)) (by simp)) he
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  have he (a : ℕ) : z^a ∈ roots k ↔ Even a := by
    rw [mem_roots (by omega : 0<k),←pow_mul,mul_comm a,pow_mul,Phase.half_neg hr (by omega)]
    exact neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)
  rw [show pattern (2*k) j d ∩ roots k = (pattern (2*k) j d).filter (· ∈ roots k) by ext; simp,
    card_filter,ht]
  simp only [sum_insert (by simp [h₁,h₂] : z^j ∉ ({z^(j+d),z^(j+17*d)} : Finset ℂ)),
    sum_insert (by simpa using h₃ : z^(j+d) ∉ ({z^(j+17*d)} : Finset ℂ)),sum_singleton,he]


def exampleSet (k m : ℕ) := pattern (2*k) (if Even m then 1 else 0)
  (if m=1 ∨ m=2 then 1 else 2)

theorem example_ok (hk : 272<(2*k)/(2*k).gcd (2*conductor)) (hm : m≤3) :
    TripleSet (2*k) (Four.exampleSet k m) ∧
    extra (roots (2*k)) (key (Four.exampleSet k m)) = offset k m := by
  have hi := Nat.div_le_self (2*k) ((2*k).gcd (2*conductor))
  have he : TripleSet (2*k) (Four.exampleSet k m) ∧
      ((Four.exampleSet k m) ∩ roots k).card = m := by
    unfold Four.exampleSet
    obtain ⟨Q,hs⟩ := criteria (j:=if Even m then 1 else 0) (d:=if m=1 ∨ m=2 then 1 else 2)
      hk (by split <;> decide) (by split <;> simp)
    exact ⟨Q,hs.trans (by interval_cases m <;> decide)⟩
  exact ⟨he.1,by rw [compute (by omega) he.1,he.2]⟩

end Four

end Trine

end Trace

end Directions
