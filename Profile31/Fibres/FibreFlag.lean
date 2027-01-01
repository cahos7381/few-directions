/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreBound

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! The powers of q through degree d-1 give independent directions
whenever no relation of that degree exists. -/

open Polynomial

def FreeTo (q : ℂ) (d : ℕ) :=
  ∀ p : ℚ[X], p.natDegree < d → aeval q p = 0 → p=0

def flag (q : ℂ) (j : ℕ) : AddSubgroup ℂ where
  carrier := {z | ∃ p : ℚ[X], (∀ i, j ≤ i → p.coeff i = 0) ∧ aeval q p=z}
  add_mem' := by
    rintro x y ⟨p,hp,rfl⟩ ⟨r,hr,rfl⟩
    exact ⟨p+r,fun i hi => by simp [hp _ hi,hr _ hi],_root_.map_add ..⟩
  zero_mem' := ⟨0,fun _ _ => by simp,by simp⟩
  neg_mem' := by
    rintro z ⟨p,hp,rfl⟩
    exact ⟨-p,fun i hi => by simp [hp _ hi],_root_.map_neg ..⟩

def axis (q : ℂ) (j : ℕ) := AddSubgroup.zmultiples (q^j)

variable {q : ℂ} {d j : ℕ}

theorem of_transcendental (ht : Transcendental ℚ q) (d : ℕ) : FreeTo q d := by
  intro p _ hp
  exact (transcendental_iff_injective.mp ht) (by simp [hp])

theorem of_degree (hd : d ≤ (minpoly ℚ q).natDegree) : FreeTo q d := by
  intro p h hp
  by_contra h₀
  exact (h.trans_le hd).not_ge (natDegree_le_of_dvd (minpoly.dvd ℚ q hp) h₀)

theorem flag_mono (q : ℂ) (j : ℕ) : flag q j ≤ flag q (j+1) := by
  rintro z ⟨p,hp,rfl⟩
  exact ⟨p,fun i hi => hp i (by omega),rfl⟩

theorem axis_sub (q : ℂ) (j : ℕ) : axis q j ≤ flag q (j+1) := by
  apply AddSubgroup.zmultiples_le.mpr
  exact ⟨X^j,fun i hi => by simp [coeff_X_pow,show i≠j by omega],by simp⟩

theorem independent (hf : FreeTo q d) (hj : j<d) (z : ℂ)
    (hz : z∈flag q j) (hz' : z∈axis q j) : z=0 := by
  obtain ⟨p,hp,rfl⟩ := hz
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hz'
  let r : ℚ[X] := C (m:ℚ) * X^j
  have hr : aeval q r = aeval q p := by simpa [r,zsmul_eq_mul] using hm
  have hd : (r-p).natDegree ≤ j := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [r,hi.ne',hp _ hi.le]
  have he : r=p := sub_eq_zero.mp (hf (r-p) (hd.trans_lt hj)
    (by rw [_root_.map_sub,hr,sub_self]))
  have hv : r.coeff j=0 := he.symm ▸ hp j le_rfl
  have hu : m=0 := by simpa [r,coeff_C_mul_X_pow] using hv
  rw [←hm,hu,zero_smul]

theorem flag_count (hf : FreeTo q d) (A : Finset ℂ) :
    ∑ i∈range d, entropy A (axis q i) ≤ (A.card:ℝ)*Real.log A.card := by
  have hu : ∑ i∈range d, entropy A (axis q i) ≤
      ∑ i∈range d, (entropy A (flag q (i+1))-entropy A (flag q i)) := by
    apply sum_le_sum
    intro i hi
    rw [le_sub_iff_add_le,add_comm]
    exact chain (independent hf (mem_range.mp hi)) (flag_mono _ _) (axis_sub _ _) A
  rw [sum_range_sub (fun i => entropy A (flag q i))] at hu
  exact hu.trans ((sub_le_self _ (entropy_nonnegative ..)).trans (entropy_ceiling ..))

end Fibres

end ComplexGap

end Directions.Critical
