/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpPre

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! Backward paths to a fixed site. Independence through the path
length makes the initial site determine the whole path. -/

open Fibres Tail Polynomial

variable {q x y z : ℂ} {X B : Finset ℂ} {i d : ℕ}

theorem axis_zero (hf : FreeTo q d) (hi : i<d)
    (h : x∈flag q i) (h' : q*x∈horizontal) : q*x=0 := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h'
  have hv : aeval q (C (m:ℚ))=q*aeval q p := by simpa [zsmul_eq_mul] using hm
  have hd : (Polynomial.X*p-C (m:ℚ)).natDegree ≤ i := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    rintro (_|j) hj
    · omega
    rw [coeff_sub,coeff_X_mul,hp _ (by omega),coeff_C]
    simp
  have he : Polynomial.X*p=C (m:ℚ) := sub_eq_zero.mp
    (hf _ (hd.trans_lt hi) (by rw [_root_.map_sub,_root_.map_mul,aeval_X,hv,sub_self]))
  have hm' : m=0 := by
    have ht := congrArg (fun r : ℚ[X] => r.coeff 0) he
    have hm₀ : (m:ℚ)=0 := by simpa using ht.symm
    exact_mod_cast hm₀
  rw [←hm,hm',zero_smul]

def starts (A : Finset ℂ) (q : ℂ) : ℕ → ℂ → Finset ℂ
  | 0, y => {y}
  | i+1, y => (pred A q y).biUnion (starts A q i)

theorem offset (hz : z∈starts X q i y) : q^i*z-y∈flag q i := by
  induction i generalizing y with
  | zero =>
    rw [starts,mem_singleton] at hz
    simp [hz]
  | succ i ih =>
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
    have h₁ := flag_shift (ih h)
    have h₂ := horizontal_flag q i (mem_pred.mp hx).2
    rw [mul_sub,←mul_assoc,←pow_succ'] at h₁
    simpa using (flag q (i+1)).add_mem h₁ h₂

theorem separated (hq : q≠0) (hf : FreeTo q d) (hi : i<d) (X : Finset ℂ) (y : ℂ) :
    (pred X q y : Set ℂ).PairwiseDisjoint (starts X q i) := by
  intro a ha b hb hn
  apply disjoint_left.mpr
  intro z h₁ h₂
  have hu : a-b∈flag q i := by simpa using (flag q i).sub_mem (offset h₂) (offset h₁)
  have hv : q*(a-b)∈horizontal := by
    rw [mul_sub]
    simpa using horizontal.sub_mem (mem_pred.mp ha).2 (mem_pred.mp hb).2
  exact hn (sub_eq_zero.mp ((mul_eq_zero.mp (axis_zero hf hi hu hv)).resolve_left hq))

theorem count_step (hq : q≠0) (hf : FreeTo q d) (hi : i<d)
    (X : Finset ℂ) (y : ℂ) :
    (starts X q (i+1) y).card = ∑ x∈pred X q y, (starts X q i x).card :=
  card_biUnion (separated hq hf hi X y)

theorem starts_subset (hX : X⊆B) (hy : y∈B) (q : ℂ) (i : ℕ) :
    starts X q i y ⊆ B := by
  induction i generalizing y with
  | zero => exact singleton_subset_iff.mpr hy
  | succ i ih => exact biUnion_subset.mpr fun _ hx => ih (hX (mem_pred.mp hx).1)

end Directions.Critical.ComplexGap.Sharp
