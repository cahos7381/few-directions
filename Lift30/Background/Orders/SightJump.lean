module

public import Lift30.Background.Orders.SightLayer

/-!
# A dichotomy for rational angles in a fixed coordinate system
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def orient (P : Finset ℂ) := regular P (lines P).card ∧
  rationalCodes P = codes P ∧ countPairs P = P.card*(P.card-1)

theorem all_count (he : rationalCodes P=codes P) :
    countPairs P = P.card*(P.card-1) := by
  apply sum_const_nat
  intro z hz
  have hh : P.filter (fun x => rational (x-z)) = P.erase z := by
    ext x
    rw [mem_filter,mem_erase]
    refine ⟨fun ha => ⟨sub_ne_zero.mp ha.2.1,ha.1⟩,fun ha => ⟨ha.2,rational_iff.mpr ?_⟩⟩
    have hs := code_sub_mem ha.2 hz ha.1
    rw [←he] at hs
    exact (mem_filter.mp hs).2
  rw [hh,card_erase_of_mem hz]

theorem jump (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (he : P.card^5*constant < (countPairs P)^3) : orient P := by
  have hr := forces_regular hg hn hm he
  have hp : 0<countPairs P := by
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc,zero_pow (by decide : 3 ≠ 0)] at he
    omega
  have ha := hr.all (enough_directions (by omega)) hp
  exact ⟨hr,ha,all_count ha⟩

theorem near (hg : General P) (hz : z∈P) :
    (rationalCodes P).card - slack P ≤ (P.filter (fun x => rational (x-z))).card := by
  let f := fan z
  have hi := hg.fan_injective hz (erase_subset z P) (notMem_erase z P)
  have hs (x) (hx : x ∈ P.erase z) : f x ∈ codes P :=
    code_sub_mem (mem_erase.mp hx).2 hz (mem_erase.mp hx).1
  obtain ⟨T,ht,hb,he⟩ := overlap (U:=codes P) hi hs (filter_subset (fun d => ∃ h : ℕ, 0<h ∧ d^h=1)
    (codes P))
  have hc : T ⊆ P.filter (fun x => rational (x-z)) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_erase.mp (ht hx)).2,rational_iff.mpr (mem_filter.mp (he x hx)).2⟩
  rw [card_erase_of_mem hz] at hb
  unfold slack rationalCodes
  have := card_le_card hc
  rw [card_lines]
  omega

theorem rays (hg : General P) :
    P.card*((rationalCodes P).card - slack P) ≤ countPairs P := by
  have ht := sum_le_sum (s:=P) (fun z hz => near hg hz)
  rw [sum_const,smul_eq_mul] at ht
  exact ht

end Sight

end Directions
