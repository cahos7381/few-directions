/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVCut

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

variable {d n m k : ℕ} {B : Finset (Grid d)}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A S T : Finset V} {x y v : V} {f h : V →ₗ[ℚ] ℚ}

theorem differences {b : Fin (d+1) → V} (hb : LinearIndependent ℚ b) :
    LinearIndependent ℚ (fun j : Fin d => b j.succ - b 0) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let a : Fin (d+1) → ℚ := Fin.cons (-(∑ k,c k)) c
  have ha : ∑ i, a i • b i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [a,Fin.cons_zero,Fin.cons_succ,neg_smul]
    rw [neg_add_eq_sub]
    simpa only [smul_sub,sum_sub_distrib,sum_smul] using hc
  simpa [a] using Fintype.linearIndependent_iff.mp hb a ha j.succ

/-- The simplex contribution for a full spanning set in a homogeneous lift. -/
theorem simplex [Module.Finite ℚ V] (hd : finrank ℚ V=d+1)
    (ht : Submodule.span ℚ (S : Set V)=⊤) (n : ℕ) :
    (n+d).choose d ≤ (n • S).card := by
  obtain ⟨b,hb,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (S : Set V)
  have he : finrank ℚ (Submodule.span ℚ (S : Set V)) = d+1 := by
    rw [ht]
    simpa using hd
  let e := finCongr he.symm
  let c := b ∘ e
  have hcs (j : Fin (d+1)) : c j ∈ S := hb _
  have hc := differences (hi.comp e e.injective)
  let u : Fin d → V := fun j => c j.succ - c 0
  have hu : Simplex.moves u + {c 0} ⊆ S := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    rw [mem_singleton.mp hy]
    rcases Simplex.mem_moves.mp hx with rfl|⟨j,rfl⟩
    · rw [zero_add];exact hcs 0
    rw [show u j = c j.succ - c 0 from rfl,sub_add_cancel]
    exact hcs _
  have hs := card_le_card (nsmul_subset_nsmul_left (n:=n) hu)
  rw [nsmul_add,nsmul_singleton,card_add_singleton] at hs
  rw [←Simplex.card_solid hc]
  exact hs

end Toric.Volume

end ComplexGap


end Directions.Critical
