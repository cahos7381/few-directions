module

public import Lift30.Background.Groups.ChainReflect

/-!
# A fixed-weight binary bracelet formula in integer arithmetic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Brace

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Symmetry
def spinSum (N n : ℕ) :=
  ∑ d∈(N.gcd n).divisors, d.totient*(N/d).choose (n/d)

def mirrorSum (N n : ℕ) :=
  if Odd N then N*oneFix N n else (N/2)*(twoFix N n+noFix N n)

def braceletCount (N n : ℕ) := (spinSum N n+mirrorSum N n)/(2*N)

theorem rotations (hp : 0<N) (hc : c∈roots N) :
    Cycles.Uniform (roots N) (rotation c) (orderOf c) := by
  have hn := unit_ne (roots_unit hp hc)
  have hd := orderOf_dvd_of_pow_eq_one ((mem_roots hp).mp hc)
  refine ⟨Nat.pos_of_dvd_of_pos hd hp,(rotation c).injective,?_,?_,?_⟩
  · intro z hz
    rw [rotation_apply hn]
    exact mul_mem_roots hp hc hz
  · intro z _
    change (⇑(rotation c))^[orderOf c] z=z
    rw [iterate_rotate hn,pow_orderOf_eq_one,one_mul]
  intro z hz i hi j hj he
  dsimp only at he
  rw [iterate_rotate hn,iterate_rotate hn] at he
  exact (pow_injOn_Iio_orderOf (x:=c)) (mem_range.mp hi) (mem_range.mp hj)
    (mul_right_cancel₀ (unit_ne (roots_unit hp hz)) he)

theorem rotated_sum (hp : 0<N) (n : ℕ) :
    (∑ c∈roots N, (Phase.fixedSets (roots N) n (rotation c)).card)=spinSum N n := by
  rw [spinSum,←rotation_total hp]
  exact sum_congr rfl fun c hc => by
    simpa only [Phase.fixedSets,card_roots hp] using (rotations hp hc).fixed_count n

theorem mirrored_sum (hp : 0<N) (hn : 2≤n) :
    (∑ c∈roots N, (Phase.fixedSets (roots N) n (reflection c)).card)=mirrorSum N n := by
  rw [mirrorSum]
  split
  · rename_i ho
    exact (sum_const_nat fun _ hc => odd_reflect ho (by omega : 0<n) hc).trans
      (by rw [card_roots hp])
  rename_i h
  have he := Nat.not_odd_iff_even.mp h
  obtain ⟨l,rfl⟩ := even_iff_two_dvd.mp he
  have hl : 0<l := by omega
  have hs := sub_roots hl hp (dvd_mul_left ..)
  rw [←sum_sdiff hs,add_comm,show 2*l/2=l by omega,mul_add]
  congr 1
  · exact (sum_const_nat fun _ hc => even_reflect hl hn (hs hc) hc).trans
      (by rw [card_roots hl])
  exact (sum_const_nat fun _ hc => even_free hl n (mem_sdiff.mp hc).1 (mem_sdiff.mp hc).2).trans
    (by rw [card_sdiff_of_subset hs,card_roots hp,card_roots hl,show 2*l-l=l by omega])

theorem bracelet_formula (hn : 5≤n) (hN : 5≤N) :
    (bracelets N n).card=braceletCount N n := by
  have hp : 0<N := by omega
  have hf := count_by_actions hn hN
  rw [group,sum_union (separated hp),sum_image (rotation_inj hp),sum_image (reflect_inj hp),
    rotated_sum hp,mirrored_sum hp (by omega)] at hf
  rw [braceletCount,←hf,Nat.mul_div_cancel _ (by omega)]

end Turn.Brace

end Directions
