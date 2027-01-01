/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {x a : ℂ}

def coeff (q : Fin d → ℂ) := Algebra.adjoin ℤ (Set.range q)

def lattice (q : Fin d → ℂ) (v : Fin r → ℂ) :=
  Submodule.span ℤ {x : ℂ | ∃ i : Fin r, ∃ j : Fin d → ℕ, x = (∏ l, q l^(j l)) * v i}

theorem fraction (hx : x∈field q) :
    ∃ a∈coeff q, a≠0 ∧ a*x ∈ coeff q := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact ⟨1,one_mem _,one_ne_zero,by rw [one_mul]; exact Algebra.subset_adjoin hy⟩
  | algebraMap r =>
    have hd : (r.den:ℂ)≠0 := by exact_mod_cast r.den_ne_zero
    refine ⟨r.den,_root_.natCast_mem _ _,hd,?_⟩
    change (r.den:ℂ)*(r:ℂ)∈_
    rw [Rat.cast_def,mul_div_cancel₀ _ hd]
    exact intCast_mem _ _
  | add x y _ _ ix iy =>
    obtain ⟨a,ha,hn,hu⟩ := ix
    obtain ⟨b,hb,hm,hv⟩ := iy
    refine ⟨a*b,mul_mem ha hb,mul_ne_zero hn hm,?_⟩
    rw [show a*b*(x+y)=b*(a*x)+a*(b*y) by ring]
    exact add_mem (mul_mem hb hu) (mul_mem ha hv)
  | inv y _ ih =>
    by_cases hy : y=0
    · exact ⟨1,one_mem _,one_ne_zero,by simp [hy]⟩
    obtain ⟨a,ha,hn,hu⟩ := ih
    exact ⟨a*y,hu,mul_ne_zero hn hy,by rwa [mul_inv_cancel_right₀ hy]⟩
  | mul x y _ _ ix iy =>
    obtain ⟨a,ha,hn,hu⟩ := ix
    obtain ⟨b,hb,hm,hv⟩ := iy
    exact ⟨a*b,mul_mem ha hb,mul_ne_zero hn hm,by
      rw [mul_mul_mul_comm];exact mul_mem hu hv⟩

theorem lattice_axis (q : Fin d → ℂ) (v : Fin r → ℂ) (i : Fin r) : v i ∈ lattice q v := by
  exact Submodule.subset_span ⟨i,0,by simp⟩

theorem lattice_step (l : Fin d) (hx : x∈lattice q v) : q l*x ∈ lattice q v := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,j,rfl⟩ := hy
    refine Submodule.subset_span ⟨i,j + Pi.single l 1,?_⟩
    simp only [Pi.add_apply,pow_add,prod_mul_distrib]
    have he : ∏ t, q t ^ (Pi.single l (1:ℕ) t) = q l := by
      rw [prod_eq_single l]
      · simp
      · intro t _ h; simp [h]
      simp
    rw [he]
    ring
  | zero => rw [mul_zero];exact zero_mem _
  | add _ _ _ _ ih ik => rw [mul_add];exact add_mem ih ik
  | smul z y _ ih => rw [mul_smul_comm];exact Submodule.smul_mem _ z ih

theorem lattice_mul (ha : a∈coeff q) : ∀ {x : ℂ}, x∈lattice q v → a*x∈lattice q v := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨l,rfl⟩ := hy
    exact fun {_} h => lattice_step l h
  | algebraMap z =>
    intro x hx
    rw [←Algebra.smul_def]
    exact Submodule.smul_mem _ z hx
  | add _ _ _ _ ih ik =>
    intro x hx
    rw [add_mul]
    exact add_mem (ih hx) (ik hx)
  | mul _ _ _ _ ih ik =>
    intro x hx
    rw [mul_assoc]
    exact ih (ik hx)

end Free

end Levels

end ComplexGap

end Directions.Critical
