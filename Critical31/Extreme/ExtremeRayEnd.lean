/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Extreme.ExtremeRayRank
public import Critical31.Extreme.ExtremeRayRow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes) {i : ℤ}

theorem reverse_pair (hs : C.s = 3) (ht : C.T = 1)
    (hu : C.d (i+1) = 1) (hv : C.d (i+2) = 1) :
    ∃ s b : ℝ, InitialRule (C.A i) s b ∧
      C.p (i+1) = s • C.p i + b • C.p (i+2) := by
  let Q := (C.triple (by omega) (i+1)).rev
  have hb : Q.B = {1} := by
    change C.B (i+1+1) = _
    rw [show i+1+1=i+2 by omega,C.B_of_d_eq_one hv]
  have hh : InitialRule (C.A (i+1+2)) Q.r Q.a :=
    initial_rule Q ht hb (C.A_of_d_eq_one hu)
  have he : C.p (i+1) =
      (-Q.r) • C.p (i+1+2) + Q.a • (C.M (i+1+1) • C.p (i+1+1)) := Q.eq
  rw [show i+1+2=i+C.s by omega,C.period] at hh
  rw [show i+1+2=i+C.s by omega,C.turn,show i+1+1=i+2 by omega,
    neg_smul,smul_neg,neg_neg,C.M_of_d_eq_one hv,one_smul] at he
  exact ⟨Q.r,Q.a,hh,he⟩

/-- For a pair of exterior singletons it suffices that the initial open ray
contain six points. -/
theorem twin_row (hs : C.s = 3) (ht : C.T = 1) (hd : 6 ≤ C.d i)
    (hu : C.d (i+1) = 1) (hv : C.d (i+2) = 1) : C.ParallelRow i := by
  obtain ⟨r,a,h₁,f⟩ := C.first_pair (by omega) ht hu hv
  obtain ⟨s,b,h₂,g⟩ := C.reverse_pair hs ht hu hv
  rw [f,smul_add,smul_smul,smul_smul,← add_assoc,← add_smul] at g
  have he : (s+b*(-r)) • C.p i + (b*a) • C.p (i+1) =
      (0:ℝ) • C.p i + (1:ℝ) • C.p (i+1) := by rwa [zero_smul,one_smul,zero_add,eq_comm]
  obtain ⟨hr,ha⟩ := smul_add_inj (C.adj_pos i).ne' he
  have hh := h₁.equal_height h₂ ha (by linarith) hd
  rw [hh,one_smul] at f
  intro j hl hq x hx
  rcases (show j = i+1 ∨ j = i+2 by omega) with rfl|rfl
  · rw [C.A_of_d_eq_one hu,mem_singleton] at hx
    rw [hx,one_smul]
  rw [C.A_of_d_eq_one hv,mem_singleton] at hx
  rw [hx,one_smul,f,det_add_right,det_smul_right,det_self,mul_zero,zero_add]

theorem two_exterior_short (hs : 3 ≤ C.s) (ht : C.T = 1) (hw : 8 ≤ C.weight)
    (he : C.weight ≤ C.d i + 2) : C.ParallelRow i := by
  obtain ⟨h,hu,hv⟩ := C.exterior_count hs he
  exact C.twin_row h ht (by omega) hu hv

theorem two_exterior (hs : 3 ≤ C.s) (ht : C.T = 1) (hw : 25 ≤ C.weight)
    (hd : 1 < C.d i) (hu : C.d (i+1) = 1)
    (he : C.weight ≤ C.d i + 2) : C.ParallelRow i := by
  obtain ⟨h,_,hv⟩ := C.exterior_count hs he
  exact C.twin_row h ht (by omega) hu hv

end IndexedSpokes

end Directions.Critical
