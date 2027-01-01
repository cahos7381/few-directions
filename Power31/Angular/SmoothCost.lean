/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SmoothRecover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# A square budget for the two concentric windows
-/

variable {a b n m i j t c u v w k l z y C A B N M : ℕ} {f : ℕ → ℝ}
  {p q d e g α β ρ H δ D : ℝ} {R : ℝ → ℝ} {T : Table} {P : Finset ℂ}

namespace Smooth


def offset (z : ℕ) := 4+9*z
def dilation (z : ℕ) := (2*z+1)*9

theorem offset_ge (z : ℕ) : 4 ≤ offset z := Nat.le_add_right ..

theorem dilation_eq (z : ℕ) : dilation z = 2*offset z+1 := by
  unfold dilation offset
  ring

theorem dilation_pos (z : ℕ) : 0 < dilation z := by rw [dilation_eq];omega

theorem dilation_odd (z : ℕ) : Odd (dilation z) := ⟨offset z,dilation_eq z⟩

theorem shift_eq (hi : offset z ≤ i) (v : ℕ) :
    (i-offset z)*v+z*(9*v)=(i-4)*v := by
  unfold offset at *
  rw [←Nat.mul_assoc z,Nat.mul_comm z 9,←Nat.add_mul]
  congr 1
  omega

theorem outer_valid (hi : offset z ≤ i) (hb : (i+offset z+1)*v ≤ M) :
    (i-offset z)*v+(2*z+1)*(9*v) ≤ M := by
  rw [←Nat.mul_assoc (2*z+1),←Nat.add_mul]
  have h : i-offset z+(2*z+1)*9=i+offset z+1 := by unfold offset at *;omega
  rwa [h]

theorem inner_valid (hi : offset z ≤ i) (hb : (i+offset z+1)*v ≤ M) :
    (i-4)*v+9*v ≤ M := by
  have h := offset_ge z
  rw [←Nat.add_mul]
  exact (Nat.mul_le_mul_right v (by omega : i-4+9 ≤ i+offset z+1)).trans hb

theorem outer_hit {G : Finset ℕ} (hi : offset z ≤ i)
    (hg : (G ∩ bar ((i-4)*v) (9*v)).Nonempty) :
    (G ∩ bar ((i-offset z)*v) ((2*z+1)*(9*v))).Nonempty := by
  obtain ⟨x,hx⟩ := hg
  obtain ⟨hx,hh⟩ := mem_inter.mp hx
  rw [mem_bar,←shift_eq hi] at hh
  rw [add_mul,one_mul,Nat.mul_assoc]
  exact ⟨x,mem_inter.mpr ⟨hx,mem_bar.mpr (by omega)⟩⟩

def localCost (T : Table) (z i v : ℕ) :=
  if offset z ≤ i ∧ (i+offset z+1)*v ≤ T.M then
    T.E ((i-offset z)*v) (dilation z*v) ^ 2
  else 0

theorem localCost_nonneg (T : Table) (z i v : ℕ) : 0 ≤ localCost T z i v := by
  unfold localCost
  split <;> positivity

theorem localCost_eq (T : Table) (hi : offset z ≤ i) (hb : (i+offset z+1)*v ≤ T.M) :
    localCost T z i v = T.E ((i-offset z)*v) ((2*z+1)*(9*v))^2 := by
  rw [localCost,ite_eq_left ⟨hi,hb⟩,dilation,Nat.mul_assoc]

theorem local_zero_eq (T : Table) (hi : offset z ≤ i) (hb : (i+offset z+1)*v ≤ T.M) :
    localCost T 0 i v = T.E ((i-4)*v) (9*v)^2 := by
  have h₁ : offset 0 ≤ i := (offset_ge z).trans hi
  have h₂ : (i+offset 0+1)*v ≤ T.M := by
    have h : offset 0 ≤ offset z := offset_ge z
    exact (Nat.mul_le_mul_right v (by omega : i+offset 0+1 ≤ i+offset z+1)).trans hb
  rw [localCost,ite_eq_left ⟨h₁,h₂⟩]
  rfl

theorem local_deck (T : Table) (z : ℕ) (hv : 0 < v) :
    (∑ i ∈ slots T.M 1 v, (v:ℝ)*localCost T z i v) ≤
      deck T.M (dilation z) v (energy T.E) := by
  let J := (slots T.M 1 v).filter fun i => offset z ≤ i ∧ (i+offset z+1)*v ≤ T.M
  let h := fun i => i-offset z
  have hi : Set.InjOn h (J : Set ℕ) := by
    intro i hi j hj hh
    have ha := (mem_filter.mp hi).2.1
    have hb := (mem_filter.mp hj).2.1
    unfold h at hh
    omega
  have hsub : J.image h ⊆ slots T.M (dilation z) v := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hj
    unfold h
    rw [slots_iff hv,dilation_eq,show j-offset z+(2*offset z+1)=j+offset z+1 by omega]
    exact hr
  let U := fun i => energy T.E (i*v) (dilation z*v)
  have hu : (∑ i ∈ J, U (h i)) ≤ deck T.M (dilation z) v (energy T.E) := by
    rw [←sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by unfold U energy;positivity
  refine le_trans ?_ hu
  simp only [localCost,mul_ite,mul_zero,←sum_filter]
  apply sum_le_sum
  intro i _
  have hh : (v:ℝ) ≤ ((dilation z*v:ℕ):ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_left v (dilation_pos z))
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

def joint (T : Table) (z : ℕ) (D : ℝ) (i v : ℕ) :=
  D*(localCost T 0 i v + localCost T z i v)

theorem joint_nonneg (T : Table) (z : ℕ) (hD : 0 ≤ D) (i v : ℕ) :
    0 ≤ joint T z D i v :=
  mul_nonneg hD (add_nonneg (localCost_nonneg ..) (localCost_nonneg ..))

theorem joint_deck (T : Table) (z : ℕ) (hD : 0 ≤ D) (hb : 0 < b) (r : ℕ) :
    fee T.M b (joint T z D) r ≤
      D*(deck T.M (dilation 0) (2^r*b) (energy T.E) +
        deck T.M (dilation z) (2^r*b) (energy T.E)) := by
  have hv : 0 < 2^r*b := by positivity
  unfold fee joint
  simp_rw [mul_left_comm ((2^r*b:ℕ):ℝ) D]
  rw [←mul_sum]
  simp_rw [mul_add ((2^r*b:ℕ):ℝ)]
  rw [sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (local_deck T 0 hv) (local_deck T z hv)) hD

def budget (C z : ℕ) (D : ℝ) : ℝ :=
  D * (24704 * ((dilation 0:ℝ)+dilation z) * (10000*C+1))

theorem budget_nonneg (C z : ℕ) (hD : 0 ≤ D) : 0 ≤ budget C z D := by
  unfold budget;positivity

theorem joint_total (ht : T.On P C) (hb : LineBound P B) (hB : B^2 ≤ T.small)
    (hn : T.N ≤ b) (hD : 0 ≤ D) (z d : ℕ) :
    (∑ t ∈ range d, fee T.M b (joint T z D) t) ≤ budget C z D*T.M := by
  have h₁ := ht.budget hb hB (dilation_odd 0) hn d
  have h₂ := ht.budget hb hB (dilation_odd z) hn d
  have h₃ := sum_le_sum (s:=range d) fun t _ =>
    joint_deck T z hD (T.N_pos.trans_le hn) t
  rw [←mul_sum,sum_add_distrib] at h₃
  refine h₃.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hD).trans ?_)
  unfold budget
  exact le_of_eq (by ring)

end Smooth

end Directions.BandGap.Lift.Polar
