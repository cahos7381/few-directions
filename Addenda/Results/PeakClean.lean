module

public import Addenda.Results.Radius

/-!
# Removing the special roots and separating integer observers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Peak

open Third LinearBound Trim Duo Radius Conductor Chord

variable {h k n m a i j : ℕ} {x y z p q d : ℂ} {A B T U V S P Q : Finset ℂ}

def free (x : ℂ) := x^6 ≠ 1

structure Base (z : ℂ) (h : ℕ) : Prop where
  big : 525 < h
  odd : Odd h
  prim : IsPrimitiveRoot z h

theorem Base.pos (b : Base z h) : 0 < h := by have := b.big;omega

theorem Base.long (b : Base z h) : High z h :=
  High.of_large b.odd b.big b.prim.dvd_of_pow_eq_one

theorem Base.pow (b : Base z h) : z^h = 1 := b.prim.pow_eq_one

theorem Base.unit (b : Base z h) : ‖z‖ = 1 := pow_unit b.pos b.pow

theorem Base.mem (b : Base z h) : z ∈ roots h := (mem_roots b.pos).mpr b.pow

theorem Base.free (b : Base z h) : Peak.free z :=
  b.long.ne (by decide : 0 < 6) (by decide)

theorem Base.no_one (b : Base z h) : z ≠ 1 := fun e => b.free (by rw [e,one_pow])

theorem Base.free_sq (b : Base z h) : Peak.free (z^2) := by
  intro e
  exact b.prim.pow_ne_one_of_pos_of_lt (show 2*6 ≠ 0 by decide)
    (by have := b.big;omega) ((pow_mul z 2 6).trans e)

theorem Base.back (b : Base z h) : conj z ∈ roots h :=
  (mem_roots b.pos).mpr (conjugate b.pow)

theorem Base.free_back (b : Base z h) : Peak.free (conj z) := by
  intro e
  have he := conjugate e
  rw [starRingEnd_self_apply] at he
  exact b.free he

theorem Base.complex (b : Base z h) : conj z ≠ z := b.long.nonreal b.unit

theorem Base.plus (b : Base z h) : 1+z ≠ 0 := by
  intro e
  exact b.complex (by rw [eq_neg_of_add_eq_zero_right e,map_neg,map_one])

theorem Base.rot (b : Base z h) : z^2 ∈ roots h := by
  rw [pow_two]
  exact mul_mem_roots b.pos b.mem b.mem

theorem nat_reg (hi : 2 ≤ i) : Regular (i : ℚ) := by
  apply Regular.val
  · exact_mod_cast (show i ≠ 0 by omega)
  have ht : 1 < i^2 := by nlinarith
  exact_mod_cast (Ne.symm ht.ne)

theorem old_free {r : ℚ} (hh : 0 < h) (ho : Odd h) (hx : x ∈ roots h) (hf : free x)
    (J : Regular r) : code (x+r) ∉ roots h := by
  have hu := roots_unit hh hx
  have ht := through_partner hu J.out
  intro hd
  have hD : fan (-(r:ℂ)) x ∈ roots h := by rwa [fan, sub_neg_eq_add]
  have hy : (partner (-(r:ℂ)) x)^h = -1 := by
    rw [partner,div_pow,ho.neg_pow,(mem_roots hh).mp hD,(mem_roots hh).mp hx,div_one]
  have hv : (partner (-(r:ℂ)) x)^(2*h) = 1 := by rw [pow_mul',hy];norm_num
  have hr := pow_unit (by omega : 0 < 2*h) hv
  have he : fan (-(r:ℂ)) x = fan (-(r:ℂ)) (partner (-(r:ℂ)) x) := by
    rw [ht.fan_eq hu J.out,ht.swap.fan_eq hr J.out,mul_comm]
  have hn : x ≠ partner (-(r:ℂ)) x := by
    intro e
    rw [←e,(mem_roots hh).mp hx] at hy
    norm_num at hy
  exact hf (direction_secant_order (dvd_refl 6) (one_pow 6)
    (neg_mem (IntermediateField.algebraMap_mem _ r)) (Regular.real r) J.left J.out
    ⟨h,hh,(mem_roots hh).mp hx⟩ ⟨2*h,by omega,hv⟩ hn he).1

theorem nat_clear (hh : 0 < h) (hx : x ∈ roots h) (hy : y ∈ roots h)
    (hf : free x) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (he : code (x+i) = code (y+j)) : x = y ∧ i = j := by
  have hx' : Radius.torsion x := ⟨h,hh,(mem_roots hh).mp hx⟩
  have hy' : Radius.torsion y := ⟨h,hh,(mem_roots hh).mp hy⟩
  have R := nat_reg hi
  have J := nat_reg hj
  have hv : fan (-((i:ℚ):ℂ)) x = fan (-((j:ℚ):ℂ)) y := by
    simp only [fan,sub_neg_eq_add,Rat.cast_natCast];exact he
  have h₁ : i = j := by
    by_contra hne
    have hc : i^2 ≠ j^2 := fun h => hne (by nlinarith)
    have hd : (-((i:ℚ):ℂ))^2 ≠ (-((j:ℚ):ℂ))^2 := by
      rw [neg_sq,neg_sq];exact_mod_cast hc
    have b : Conductor.Base 6 (-((i:ℚ):ℂ)) (-((j:ℚ):ℂ)) :=
      ⟨by decide,by decide,⟨1,one_pow _,neg_mem (IntermediateField.algebraMap_mem _ (i:ℚ)),
        neg_mem (IntermediateField.algebraMap_mem _ (j:ℚ))⟩,
        Regular.real _,Regular.real _,R.left,J.left,R.out,J.out,hd⟩
    exact hf (b.sixth_cut hx' hy' hv).1
  subst j
  refine ⟨?_,rfl⟩
  by_contra hne
  exact hf (direction_secant_order (dvd_refl 6) (one_pow 6)
    (neg_mem (IntermediateField.algebraMap_mem _ (i:ℚ))) (Regular.real _) R.left R.out
      hx' hy' hne hv).1

def advance (z x : ℂ) := code (x+1+z)

theorem Base.avoid (b : Base z h) (hx : x ∈ roots h) (hy : y ∈ roots h)
    (hx' : x ≠ 1) (hy' : y ≠ 1) (hi : 2 ≤ i) :
    advance z x ≠ code (y+i) := by
  intro he
  have hm : code (x+1+z) = code (y+((i:ℚ):ℂ)) := by rw [Rat.cast_natCast];exact he
  have hn : ¬ Directions.Torsion.Sign y := by
    intro ha
    apply hy'
    exact real_root b.odd ((mem_roots b.pos).mp hy) (by rcases ha with rfl|rfl <;> simp)
  have hh := (b.long.contact (nat_reg hi) ⟨h,b.pos,(mem_roots b.pos).mp hx⟩
    ⟨h,b.pos,b.pow⟩ ⟨h,b.pos,(mem_roots b.pos).mp hy⟩).mp hm
  have ht : (2:ℚ) ≤ i := by exact_mod_cast hi
  rcases hh with ⟨_,ha⟩|⟨ha,_⟩|⟨_,⟨ha,_⟩|⟨ha,_⟩⟩
  · exact hn ha
  · exact hx' ha
  · linarith
  linarith

theorem Base.next (b : Base z h) : advance z z ∉ roots h := by
  rw [advance,last_code]
  exact old_free b.pos b.odd b.mem b.free half

theorem Base.distinct (b : Base z h) : advance z z ≠ advance z 1 := by
  unfold advance
  rw [first_code,Rat.cast_ofNat]
  exact b.avoid b.mem b.mem b.no_one b.no_one (le_refl 2)

end Peak

end Directions
