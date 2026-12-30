module

public import Addenda.Angles.AngleFlatRows

/-!
# The period divides every full-rank determinant and is bounded by two to the rank
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
variable {i₁ i₂ i₃ i₄ : Fin (n+1)} {t : ℤ}
  {f g : Fin (n+1) → ℝ} {u v w : Fin (n+1) → ℤ}

theorem normals_integral (hf : f 0=0) : integral (normals f) (f ∘ Fin.succ) := by
  intro p hp
  obtain ⟨i,j,k,l,t,_,he,rfl⟩ := (mem_filter.mp hp).2
  refine ⟨-t,?_⟩
  rw [coeff_real hf,Int.cast_neg]
  linarith

theorem tie_solution (hf : f 0=0) (hu : u 0=0) :
    tied 0 f N u ↔ solution (normals f) (f ∘ Fin.succ) N (u ∘ Fin.succ) := by
  constructor
  · intro hh p hp
    obtain ⟨i,j,k,l,t,ht,he,rfl⟩ := (mem_filter.mp hp).2
    have h : (rise u i j k l:ℝ) + (t:ℝ)*N=0 := by exact_mod_cast hh.2 i j k l t ht he
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,coeff_real hf,coeff_int hu]
    linear_combination h + (N:ℝ)*he
  intro hh
  refine ⟨hu,?_⟩
  intro i j k l t ht he
  have hr := hh _ (coeff_mem ht he)
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,coeff_real hf,coeff_int hu] at hr
  unfold slack
  have h : (rise u i j k l:ℝ) + (t:ℝ)*N=0 := by
    linear_combination hr - (N:ℝ)*he
  exact_mod_cast h

theorem lattice_iff (hf : f 0=0) :
    period 0 f∣N ↔ ∃ z,solution (normals f) (f ∘ Fin.succ) N z := by
  rw [index_iff]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,(tie_solution hf hu.1).mp hu⟩
  rintro ⟨z,hz⟩
  refine ⟨Fin.cons 0 z,(tie_solution hf (Fin.cons_zero ..)).mpr ?_⟩
  simpa [Function.comp_def] using hz

theorem period_minor (hf : f 0=0) (ha : full (normals f) A s) :
    period 0 f ∣ A.det.natAbs :=
  (lattice_iff hf).mpr (ha.solution (normals_integral hf))

theorem period_power (hf : f 0=0) :
    period 0 f≤2^rank (normals f) := by
  obtain ⟨A,s,ha⟩ := complete (normals f)
  have hh := ha.cost (fun _ => normal_band)
  rw [←Int.natCast_natAbs] at hh
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr ha.1.1) (period_minor hf ha)).trans (by exact_mod_cast hh)

end AngleFlat

end Directions
