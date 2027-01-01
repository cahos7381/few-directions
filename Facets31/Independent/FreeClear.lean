/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeLattice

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

theorem local_clear (hx : x ∈ Submodule.span (field q) (Set.range v)) :
    ∃ a∈coeff q, a≠0 ∧ a*x∈lattice q v := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact ⟨1,one_mem _,one_ne_zero,by rw [one_mul];exact lattice_axis q v i⟩
  | zero => exact ⟨1,one_mem _,one_ne_zero,by rw [mul_zero];exact zero_mem _⟩
  | add x y _ _ ix iy =>
    obtain ⟨a,ha,hn,hu⟩ := ix
    obtain ⟨b,hb,hm,hv⟩ := iy
    refine ⟨a*b,mul_mem ha hb,mul_ne_zero hn hm,?_⟩
    rw [show a*b*(x+y)=b*(a*x)+a*(b*y) by ring]
    exact add_mem (lattice_mul hb hu) (lattice_mul ha hv)
  | smul y x _ ih =>
    obtain ⟨a,ha,hn,hu⟩ := ih
    obtain ⟨b,hb,hm,hv⟩ := fraction y.property
    refine ⟨a*b,mul_mem ha hb,mul_ne_zero hn hm,?_⟩
    change a*b*((y:ℂ)*x) ∈ _
    rw [show a*b*((y:ℂ)*x) = b*(y:ℂ)*(a*x) by ring]
    exact lattice_mul hv hu

theorem common_clear {S : Finset ℂ} (hs : ∀ x∈S, x ∈ Submodule.span (field q) (Set.range v)) :
    ∃ a∈coeff q, a≠0 ∧ ∀ x∈S, a*x∈lattice q v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,one_ne_zero,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,ha,hn,hu⟩ := local_clear (hs x (mem_insert_self ..))
    obtain ⟨b,hb,hm,hv⟩ := ih (fun y hy => hs y (mem_insert_of_mem hy))
    refine ⟨a*b,mul_mem ha hb,mul_ne_zero hn hm,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · rw [mul_comm a,mul_assoc]
      exact lattice_mul hb hu
    rw [mul_assoc]
    exact lattice_mul ha (hv _ hy)

theorem lattice_div (a : ℂ) (hx : x∈lattice q v) :
    x/a ∈ lattice q (fun i => v i/a) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,j,rfl⟩ := hy
    exact Submodule.subset_span ⟨i,j,mul_div_assoc ..⟩
  | zero => rw [zero_div];exact zero_mem _
  | add _ _ _ _ ih ik => rw [add_div];exact add_mem ih ik
  | smul z y _ ih => rw [smul_div_assoc];exact Submodule.smul_mem _ z ih

theorem lattice_cover {S : Finset ℂ} (hs : ∀ x∈S, x ∈ Submodule.span (field q) (Set.range v)) :
    ∃ w : Fin r → ℂ, ∀ x∈S, x ∈ lattice q w := by
  obtain ⟨a,_,hn,hu⟩ := common_clear hs
  exact ⟨fun i => v i/a,fun x hx => by
    simpa only [mul_div_cancel_left₀ _ hn] using lattice_div a (hu x hx)⟩

end Free

end Levels

end ComplexGap

end Directions.Critical
