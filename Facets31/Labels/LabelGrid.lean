/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelMove

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {C M k : ℕ}
variable (h : Frame q v A C e)

def box (d N : ℕ) : Finset (Grid d) :=
  Fintype.piFinset fun _ => Finset.Ico (0:ℤ) (N:ℤ)

theorem mem_box {N : ℕ} {z : Grid d} :
    z∈box d N ↔ ∀ i, 0≤z i ∧ z i < N := by
  simp only [box,Fintype.mem_piFinset,mem_Ico]

theorem box_card (d N : ℕ) : (box d N).card=N^d := by
  simp [box,Fintype.card_piFinset,Int.card_Ico]

theorem shifted {N : ℕ} {n : Grid d} (hn : n∈box d N) (i : Option (Fin d)) :
    n+shift i∈box d (N+1) := by
  apply mem_box.mpr
  intro j
  obtain ⟨hu,hv⟩ := mem_box.mp hn j
  cases i with
  | none => simp only [shift,add_zero]; omega
  | some i =>
    simp only [shift,Pi.add_apply,unit,Pi.single_apply]
    split <;> omega

def part (m : ℕ) (n : Grid d) : Grid d := fun i => n i / (m:ℤ)
def outer (m : ℕ) (j : Grid d) : Grid d := fun i => m*j i
def corner (m : ℕ) (n : Grid d) := outer m (part m n)

theorem part_mem (hm : 0<m) {n : Grid d} (hn : n∈box d (m*M)) :
    part m n ∈ box d M := by
  apply mem_box.mpr
  intro i
  obtain ⟨h₀,h₁⟩ := mem_box.mp hn i
  refine ⟨Int.ediv_nonneg h₀ (by positivity),(Int.ediv_lt_iff_lt_mul (by positivity)).mpr ?_⟩
  rwa [Nat.cast_mul,mul_comm] at h₁

include h in
theorem Frame.close (hm : 0<m) (n : Grid d) :
    Action A (d*m*e) (mono q (n-corner m n)) := by
  let s : Fin d → Fin (m+1) := fun i => ⟨(n i % m).toNat,by
    have := Int.emod_lt_of_pos (n i) (show 0<(m:ℤ) by positivity)
    omega⟩
  have he : mono q (n-corner m n)=Dimension.word q s := by
    refine prod_congr rfl fun i _ => ?_
    rw [←zpow_natCast]
    congr 1
    simp only [Pi.sub_apply,corner,outer,part,←Int.emod_def,s]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))).symm
  rw [he]
  exact Dimension.word_action h.action s


end Label

end ComplexGap

end Directions.Critical
