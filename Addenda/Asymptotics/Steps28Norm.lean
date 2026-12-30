module

public import Addenda.Asymptotics.Steps28Project
public import Lift30.Background.Rigidity.Escape28HeightCount
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# A rational height bound for the field norm of a bounded integral sum

Writing multiplication in one fixed basis, the determinant is homogeneous
of degree [E : Q]. The common denominator is independent of the word.
-/

@[expose] public section
noncomputable section

open Finset Module

namespace Directions.BandGap.Escape28.Clock.Steps

variable {ι α : Type} {d e : ℕ}

def Bound (d : ℕ) (f : (ι → ℤ) → ℚ) : Prop :=
  ∃ k C : ℕ, 0 < k ∧ ∀ m R, Small m R →
    ∃ y : ℤ, (k:ℚ) * f m = y ∧ y.natAbs ≤ C * R^d

theorem Bound.of_lift {f : (ι → ℤ) → ℚ} (h : Lift f) : Bound 1 f := by
  simpa only [Bound,Lift,Small,pow_one] using h

theorem Bound.const (z : ℤ) : Bound (ι := ι) 0 (fun _ => (z:ℚ)) :=
  ⟨1,z.natAbs,one_pos,fun _ _ _ => ⟨z,by simp,by simp⟩⟩

theorem Bound.add {f g : (ι → ℤ) → ℚ} (hf : Bound d f) (hg : Bound d g) :
    Bound d fun m => f m + g m := by
  obtain ⟨k,C,hk,h⟩ := hf
  obtain ⟨l,D,hl,h'⟩ := hg
  refine ⟨k*l,l*C+k*D,by positivity,fun n R hn => ?_⟩
  obtain ⟨p,hp,hu⟩ := h n R hn
  obtain ⟨q,hq,hv⟩ := h' n R hn
  refine ⟨l*p+k*q,?_,?_⟩
  · push_cast
    rw [← hp,← hq]
    ring
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,add_mul,mul_assoc,
    mul_assoc k D]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv)

theorem Bound.mul {f g : (ι → ℤ) → ℚ} (hf : Bound d f) (hg : Bound e g) :
    Bound (d+e) fun m => f m * g m := by
  obtain ⟨k,C,hk,h⟩ := hf
  obtain ⟨l,D,hl,h'⟩ := hg
  refine ⟨k*l,C*D,by positivity,fun n R hn => ?_⟩
  obtain ⟨p,hp,hu⟩ := h n R hn
  obtain ⟨q,hq,hv⟩ := h' n R hn
  refine ⟨p*q,?_,?_⟩
  · rw [Nat.cast_mul,Int.cast_mul,← hp,← hq,mul_mul_mul_comm]
  rw [Int.natAbs_mul,pow_add,mul_mul_mul_comm C]
  exact Nat.mul_le_mul hu hv

theorem Bound.sum (s : Finset α) (f : α → (ι → ℤ) → ℚ)
    (h : ∀ a, Bound d (f a)) : Bound d fun n => ∑ a ∈ s, f a n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,fun _ _ _ => ⟨0,by simp,by simp⟩⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

theorem Bound.prod (s : Finset α) (f : α → (ι → ℤ) → ℚ)
    (h : ∀ a, Bound 1 (f a)) : Bound s.card fun n => ∏ a ∈ s, f a n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bound.const (ι := ι) 1)
  | @insert a s ha ih =>
    simp only [card_insert_of_notMem ha,prod_insert ha,add_comm s.card]
    exact (h a).mul ih

variable {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [Fintype ι]

theorem norm_bound (w : ι → E) :
    Bound (finrank ℚ E) (fun m => Algebra.norm ℚ (word w m)) := by
  classical
  let b := Module.finBasis ℚ E
  let M := Algebra.leftMulMatrix b
  have hh (i j) : Bound 1 fun m => M (word w m) i j := by
    simp only [word,map_sum,map_zsmul,Matrix.sum_apply,Matrix.smul_apply]
    simp only [zsmul_eq_mul]
    exact Bound.of_lift (Lift.total univ fun k => M (w k) i j)
  simp_rw [Algebra.norm_eq_matrix_det b,Matrix.det_apply']
  apply Bound.sum
  intro σ
  have ht := (Bound.const (ι := ι) (Equiv.Perm.sign σ : ℤ)).mul
    (Bound.prod univ (fun i m => M (word w m) (σ i) i) (fun i => hh _ _))
  simpa only [Nat.zero_add,card_univ,Fintype.card_fin] using ht

theorem norm_size (w : ι → E) :
    ∃ C : ℕ, 0 < C ∧ ∀ R (u v : E), InBox w R u → InBox w R v → u ≠ 0 →
      size (Algebra.norm ℚ v / Algebra.norm ℚ u) ≤ C * R ^ finrank ℚ E := by
  obtain ⟨k,C,hk,h⟩ := norm_bound w
  refine ⟨C+1,Nat.succ_pos _,?_⟩
  rintro R _ _ ⟨m,hm,rfl⟩ ⟨l,hl,rfl⟩ hu
  obtain ⟨p,hp,hp'⟩ := h m R hm
  obtain ⟨q,hq,hq'⟩ := h l R hl
  have hk' : (k:ℚ) ≠ 0 := by positivity
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0,Int.cast_zero] at hp
    exact (mul_ne_zero hk' (Algebra.norm_ne_zero_iff.mpr hu)) hp
  have hq0 : Algebra.norm ℚ (word w l) / Algebra.norm ℚ (word w m) = (q:ℚ)/p := by
    rw [← hp,← hq,mul_div_mul_left _ _ hk']
  exact (size_ratio hp0 hq0).trans ((max_le hp' hq').trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end Directions.BandGap.Escape28.Clock.Steps
