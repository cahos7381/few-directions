module

public import Addenda.Counting.Critical28Join

/-!
# Uniform strict comparison for every rank at least three
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

def lossBound (k : ℕ) : ℕ :=
  ∑ e∈range (k+1),if 2≤e ∧ e∣k then (2:ℕ)^(k/e) else 0

def totalBill (k : ℕ) := max 2 (∑ h∈range k,bill k h)

theorem reserve (hk : 0<k) :
    2^k≤(primitiveWords k).card+lossBound k := by
  let D := k.divisors.erase 1
  let f := fun r => (roots k).powerset.filter fun X => Periodic X r
  have hs : (roots k).powerset⊆primitiveWords k ∪ D.biUnion f := by
    intro X hx
    obtain ⟨r,hr,ho,hf⟩ := period_order hk (mem_powerset.mp hx)
    by_cases he : r=1
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,ho.mpr he⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨he,hr⟩,
      mem_filter.mpr ⟨hx,(hf r hr).mpr (dvd_refl r)⟩⟩)
  have hc := card_le_card hs
  rw [card_powerset,card_roots hk] at hc
  refine hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _))
  have hu : D⊆range (k+1) := by
    intro e he
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hk
      (Nat.mem_divisors.mp (mem_erase.mp he).2).1))
  unfold lossBound
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _))
  intro e he
  obtain ⟨he,hv⟩ := mem_erase.mp he
  have hh : 2≤e := by have := Nat.pos_of_mem_divisors hv;omega
  unfold f
  rw [fixed_count hk hv,ite_eq_left (And.intro hh (Nat.mem_divisors.mp hv).1)]

theorem price (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hk : 2≤k) (hn : ¬Punctured T k) :
    (catalogue T).card≤totalBill k := by
  have ho : Odd T.card := ⟨k-1,by omega⟩
  by_cases hl : ∃ A, Solution A T ∧ LongRun A
  · obtain ⟨A,f,h⟩ := hl
    exact (h.few f (by have := f.width;omega) (fun _ hx => (in_catalogue ht ho).mp hx)).trans
      (le_max_left ..)
  let I := (range k).filter (2≤·)
  have hm : catalogue T⊆I.biUnion (row T) := by
    intro A hA
    have f := (in_catalogue ht ho).mp hA
    have hp : A.card=k := by have := f.width;omega
    rcases decomposition f hr (by omega) (by rwa [hp]) with g|⟨h,hh,b,s,he⟩
    · exact False.elim (hl ⟨_,f,g⟩)
    have ht' := s.low.many
    have hx := Nat.mul_le_mul_right h ht'
    have hv := s.low.cost
    exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩,
      (in_row ht ho).mpr ⟨f,b,s,he⟩⟩
  refine (card_le_card hm).trans (card_biUnion_le.trans ((sum_le_sum ?_).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (le_max_right ..))))
  intro h hh
  exact precise ht hr hw hk hn (mem_filter.mp hh).2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem small_numbers (hk : 3≤k) (hl : k≤12) : 2*totalBill k+lossBound k<2^k := by
  interval_cases k <;> decide

end Critical

end Bands
end Directions
