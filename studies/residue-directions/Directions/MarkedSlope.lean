/-
Few Directions Project. New general-field argument, adapting the compatible
families of Directions.JetStep and Directions.JetProbe. Apache-2.0.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.LinearCombination

/-!
# Interpolation from slopes between different labels

No order or absolute value on the ground field is used. Dual lines have
equations Z = xᵢ T - yᵢ. Compatible polynomial values of degree at most k
on those lines have top coefficients given by a single degree-k polynomial
in the xᵢ. Apply this to the product of all slopes across label classes.
-/

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.MarkedSlope

variable {F ι : Type*} [Field F] {S T : Finset ι} {E : Finset F}
  {x y z : ι → F} {i j a : ι} {k : ℕ} {W : ι → F[X]}

def slope (x y : ι → F) (i j : ι) : F := (y i - y j) / (x i - x j)

/-- Horizontal coordinates are distinct and there is no collinear triple. -/
structure Regular (S : Finset ι) (x y : ι → F) : Prop where
  sep : Set.InjOn x ↑S
  unique : ∀ i ∈ S, Set.InjOn (slope x y i) ↑(S.erase i)

def Covers (S : Finset ι) (x y z : ι → F) (E : Finset F) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, z i ≠ z j → slope x y i j ∈ E

def Compatible (S : Finset ι) (x y : ι → F) (W : ι → F[X]) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (W i).eval (slope x y i j) = (W j).eval (slope x y i j)

theorem Regular.mono (h : Regular S x y) (hT : T ⊆ S) : Regular T x y :=
  ⟨h.sep.mono (coe_subset.mpr hT), fun i hi =>
    (h.unique i (hT hi)).mono (coe_subset.mpr (erase_subset_erase i hT))⟩

theorem Regular.ne (h : Regular S x y) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    x i ≠ x j := fun he => hne (h.sep hi hj he)

theorem slope_mul (h : x i ≠ x j) :
    slope x y i j * (x i - x j) = y i - y j :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h)

def ray (x y : ι → F) (i : ι) : F[X] := C (x i) * X - C (y i)

theorem ray_sub (h : x i ≠ x a) :
    ray x y i - ray x y a = C (x i - x a) * (X - C (slope x y i a)) := by
  rw [mul_sub, ← C_mul, mul_comm (x i - x a) (slope x y i a), slope_mul h,
    map_sub, map_sub]
  unfold ray
  ring

theorem Regular.agree (h : Regular S x y) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    (ray x y i).eval (slope x y i j) = (ray x y j).eval (slope x y i j) := by
  rw [← sub_eq_zero, ← eval_sub, ray_sub (h.ne hi hj hne)]
  simp

theorem Regular.apart (h : Regular S x y) (ha : a ∈ S)
    (hi : i ∈ S.erase a) (hj : j ∈ S.erase a) (hne : i ≠ j) :
    (ray x y i).eval (slope x y i j) ≠ (ray x y a).eval (slope x y i j) := by
  obtain ⟨hia,hi⟩ := mem_erase.mp hi
  obtain ⟨hja,hj⟩ := mem_erase.mp hj
  have hdiff : slope x y i j ≠ slope x y i a := fun he =>
    hja (h.unique i hi (mem_erase.mpr ⟨hne.symm,hj⟩) (mem_erase.mpr ⟨hia.symm,ha⟩) he)
  rw [← sub_ne_zero, ← eval_sub, ray_sub (h.ne hi ha hia), eval_mul, eval_C,
    eval_sub, eval_X, eval_C]
  exact mul_ne_zero (sub_ne_zero.mpr (h.ne hi ha hia)) (sub_ne_zero.mpr hdiff)

theorem divided {A B : F[X]} (hne : x i ≠ x a) (hA : A.natDegree ≤ k+1)
    (hB : B.natDegree ≤ k+1) (he : A.eval (slope x y i a) = B.eval (slope x y i a)) :
    ∃ Q : F[X], Q.natDegree ≤ k ∧ A - B = (ray x y i - ray x y a) * Q := by
  have hd : X - C (slope x y i a) ∣ A-B :=
    dvd_iff_isRoot.mpr (show (A-B).eval (slope x y i a) = 0 by rw [eval_sub,he,sub_self])
  obtain ⟨U,hU⟩ := hd
  have hu : U.natDegree ≤ k := by
    by_cases hh : U = 0
    · simp [hh]
    have hb := (natDegree_sub_le A B).trans (max_le hA hB)
    rw [hU,natDegree_mul (X_sub_C_ne_zero _) hh,natDegree_X_sub_C] at hb
    omega
  refine ⟨C (x i - x a)⁻¹ * U,natDegree_mul_le.trans (by simpa using hu),?_⟩
  rw [ray_sub hne,mul_mul_mul_comm,← C_mul,mul_inv_cancel₀ (sub_ne_zero.mpr hne),
    map_one,one_mul,hU]

theorem lower (h : Regular S x y) (ha : a ∈ S) (hw : Compatible S x y W)
    (hd : ∀ i ∈ S, (W i).natDegree ≤ k+1) :
    ∃ V : ι → F[X], Compatible (S.erase a) x y V ∧ (∀ i ∈ S.erase a, (V i).natDegree ≤ k)
      ∧ ∀ i ∈ S.erase a, W i - W a = (ray x y i - ray x y a) * V i := by
  have get (i : ι) (hi : i ∈ S.erase a) : ∃ Q : F[X],
      Q.natDegree ≤ k ∧ W i - W a = (ray x y i - ray x y a) * Q := by
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    exact divided (h.ne hi ha hne) (hd _ hi) (hd _ ha) (hw i hi a ha hne)
  choose! V hV eqV using get
  refine ⟨V,?_,hV,eqV⟩
  intro i hi j hj hij
  have hi' := (mem_erase.mp hi).2
  have hj' := (mem_erase.mp hj).2
  have ei := congrArg (Polynomial.eval (slope x y i j)) (eqV i hi)
  have ej := congrArg (Polynomial.eval (slope x y i j)) (eqV j hj)
  simp only [eval_sub,eval_mul] at ei ej
  rw [hw _ hi' _ hj' hij, ej, ← h.agree hi' hj' hij] at ei
  exact mul_left_cancel₀ (sub_ne_zero.mpr (h.apart ha hi hj hij)) ei.symm

theorem leading (h : Regular S x y) (hw : Compatible S x y W)
    (hd : ∀ i ∈ S, (W i).natDegree ≤ k) :
    ∃ H : F[X], H.natDegree ≤ k ∧ ∀ i ∈ S, H.eval (x i) = (W i).coeff k := by
  induction k generalizing S W with
  | zero =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · exact ⟨0,by simp⟩
    refine ⟨C ((W a).coeff 0),by simp,?_⟩
    intro i hi
    rw [eval_C]
    by_cases he : a = i
    · rw [he]
    have hab := hw a ha i hi he
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd a ha)),
      eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd i hi)),eval_C,eval_C] at hab
    exact hab
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · exact ⟨0,by simp⟩
    obtain ⟨V,hv,hdv,he⟩ := lower h ha hw hd
    obtain ⟨H,hh,hH⟩ := ih (h.mono (erase_subset ..)) hv hdv
    refine ⟨C ((W a).coeff (k+1)) + (X-C (x a)) * H, ?_, ?_⟩
    · refine (natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      rw [natDegree_X_sub_C]
      omega
    intro i hi
    rw [eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_C]
    by_cases hia : i = a
    · simp [hia]
    have hi' := mem_erase.mpr ⟨hia,hi⟩
    rw [hH i hi']
    have eq := congrArg (fun Q : F[X] => Q.coeff (k+1)) (he i hi')

    rw [coeff_sub,ray_sub (h.ne hi ha hia),mul_assoc,coeff_C_mul,sub_mul (X : F[X]),coeff_sub,
      coeff_X_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hdv i hi')),
      mul_zero,sub_zero] at eq
    exact (eq_sub_iff_add_eq'.mp eq.symm)

theorem interpolate (h : Regular S x y) (hc : Covers S x y z E) :
    ∃ H : F[X], H.natDegree ≤ E.card ∧ ∀ i ∈ S, H.eval (x i) = z i := by
  let G : F[X] := ∏ t ∈ E, (X-C t)
  have hg : G.natDegree = E.card := by
    simp [G,natDegree_prod_of_monic,monic_X_sub_C]
  have hm : G.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have ht : G.coeff E.card = 1 := hg ▸ hm.coeff_natDegree
  have hw : Compatible S x y (fun i => C (z i) * G) := by
    intro i hi j hj hij
    by_cases he : z i = z j
    · simp only [he]
    have hz : G.eval (slope x y i j) = 0 := by
      unfold G
      rw [eval_prod]
      exact prod_eq_zero (hc i hi j hj he) (by simp)
    simp only [eval_mul,eval_C,hz,mul_zero]
  obtain ⟨H,hH,hi⟩ := leading (k:=E.card) h hw
    (fun _ _ => (natDegree_C_mul_le ..).trans hg.le)
  exact ⟨H,hH,fun i hp => by simpa only [coeff_C_mul,ht,mul_one] using hi i hp⟩

end Directions.MarkedSlope
