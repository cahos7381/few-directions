/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.FreeMinimax
public import Toric31.TransferGeometry
public import Toric31.Specialization.TransferPower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Transfer

namespace Dyadic

open Fibres Levels Label
open scoped Topology
variable {d n k s : ℕ} {x : Fin (d+1) → ℂ}

structure Plan (d n : ℕ) where
  base : Fin d
  row : Fin n → Option (Fin d)
  cover : ∀ i, i=base ∨ ∃ j, row j=some i

theorem plans (hd : 1≤d) (hs : d≤n+1) : Nonempty (Plan d n) := by
  let i : Fin d := ⟨0,hd⟩
  let m : Option (Fin d) → ℕ := fun l => if l=none then n+1-d+1 else 1
  have hm (l) : 0<m l := by unfold m;split <;> omega
  have hc : ∑ l, m l=n+2 := by
    rw [Fintype.sum_option]
    simp [m]
    omega
  obtain ⟨f,hf,_⟩ := Free.Heights.slots i m hm hc
  exact ⟨i,f,hf⟩

def axes (x : Fin (d+1) → ℂ) : Fin d → ℂ := x ∘ Fin.succ

def multiplier (x : Fin (d+1) → ℂ) : Option (Fin d) → ℂ
  | none => 1
  | some i => axes x i

def keep : Option (Fin d) → Finset (Fin d)
  | none => univ
  | some i => univ.erase i

def ordinate (x : Fin (d+1) → ℂ) (l : Option (Fin d)) := ∏ i∈keep l, axes x i
def anchor (x : Fin (d+1) → ℂ) : Point := (0,ordinate x none)

namespace Plan

variable (P : Plan d n)

def second (x : Fin (d+1) → ℂ) : Point := (0,ordinate x (some P.base))
def site (x : Fin (d+1) → ℂ) (j : Fin n) : Point :=
  (x 0 ^ j.val,ordinate x (P.row j))

def points (x : Fin (d+1) → ℂ) :=
  insert (anchor x) (insert (P.second x) (univ.image (P.site x)))

theorem cases {w : Point} (hw : w∈P.points x) :
    w=anchor x ∨ w=P.second x ∨ ∃ j,w=P.site x j := by
  simpa only [points,mem_insert,mem_image,mem_univ,true_and,@eq_comm _ (P.site x _) w] using hw

theorem first_mem (x : Fin (d+1) → ℂ) : anchor x∈P.points x := mem_insert_self ..
theorem second_mem (x : Fin (d+1) → ℂ) : P.second x∈P.points x :=
  mem_insert_of_mem (mem_insert_self ..)
theorem site_mem (x : Fin (d+1) → ℂ) (j : Fin n) : P.site x j∈P.points x :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))

theorem heights (x : Fin (d+1) → ℂ) :
    Free.heights (P.points x)=univ.image (ordinate x) := by
  ext a
  constructor
  · intro ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    rcases P.cases hw with rfl|rfl|⟨j,rfl⟩
    · exact mem_image_of_mem _ (mem_univ none)
    · exact mem_image_of_mem _ (mem_univ (some P.base))
    exact mem_image_of_mem _ (mem_univ (P.row j))
  intro ha
  obtain ⟨l,_,rfl⟩ := mem_image.mp ha
  cases l with
  | none => exact mem_image_of_mem _ (P.first_mem x)
  | some i =>
    rcases P.cover i with rfl|⟨j,hj⟩
    · exact mem_image_of_mem _ (P.second_mem x)
    rw [←hj]
    exact mem_image_of_mem _ (P.site_mem x j)

end Plan

theorem axis_independence (hi : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (axes x) ∧ Transcendental (field (axes x)) (x 0) := by
  refine ⟨hi.comp _ (Fin.succ_injective d),IntermediateField.transcendental_adjoin_iff.mpr ?_⟩
  unfold axes
  rw [Set.range_comp]
  exact hi.transcendental_adjoin (by simp)


end Dyadic

end Transfer

end ComplexGap

end Directions.Critical
