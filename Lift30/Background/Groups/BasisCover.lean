module

public import Lift30.Background.Groups.BasisEnds

/-!
# Restricted sums fill the interval between the two ends
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Full

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M L₀ : ℕ}

theorem sums_mono (h : A⊆B) : sums A⊆sums B := by
  intro s hs
  obtain ⟨i,hi,j,hj,hne,rfl⟩ := mem_sums.mp hs
  exact sum_mem (h hi) (h hj) hne

theorem sums_top (ha : 2≤a) (hl : 2*l+1≤m) (hu : m+3≤2*(l+a)) :
    m∈sums (Ico l (l+a)) := by
  have hs : m-2*l∈sums (range a) := by rw [interval ha,mem_Icc];omega
  obtain ⟨i,hi,j,hj,hne,he⟩ := mem_sums.mp hs
  rw [mem_range] at hi hj
  exact mem_sums.mpr ⟨l+i,mem_Ico.mpr (by omega),l+j,mem_Ico.mpr (by omega),by omega,by omega⟩

theorem low_cover (ha : 3≤a) (hl : a≤l) (hb : l+3≤2*a+b*a)
    (hm : 1≤m) (hu : m<l+a) : m∈sums (strip a b l) := by
  by_cases hm' : m≤2*a-3
  · apply sums_mono low_sub
    rw [interval (by omega : 2≤a),mem_Icc]
    omega
  by_cases hv : l≤m
  · exact mem_sums.mpr ⟨0,low_sub (mem_range.mpr (by omega)),
      m,high_sub (mem_Ico.mpr ⟨hv,hu⟩),by omega,by omega⟩
  obtain ⟨j,hj,h₁,-,h₂,h₃⟩ := peg_near (by omega : 2≤a) (by omega) hb (by omega : 2*a-2≤m) (by omega)
  exact mem_sums.mpr ⟨j,hj,m-j,low_sub (mem_range.mpr (by omega)),by omega,by omega⟩

theorem high_cover (ha : 3≤a) (hl : a≤l) (hb : l+3≤2*a+b*a)
    (hm : l+a≤m) (hu : m+3≤2*(l+a)) : m∈sums (strip a b l) := by
  by_cases hh : 2*l<m
  · exact sums_mono high_sub (sums_top (by omega) hh hu)
  by_cases he : m-l<2*a-2
  · exact mem_sums.mpr ⟨a-1,low_sub (mem_range.mpr (by omega)),m-(a-1),
      high_sub (mem_Ico.mpr (by omega)),by omega,by omega⟩
  obtain ⟨j,hj,-,h₁,h₂,h₃⟩ := peg_near (by omega : 2≤a) (by omega) hb
    (by omega : 2*a-2≤m-l) (by omega)
  exact mem_sums.mpr ⟨j,hj,m-j,high_sub (mem_Ico.mpr (by omega)),by omega,by omega⟩

theorem covered (ha : 3≤a) (hl : a≤l) (hb : l+3≤2*a+b*a) (hs : strip a b l⊆A)
    (hu : A⊆range (l+a)) : sums A=Icc 1 (2*(l+a)-3) := by
  apply Subset.antisymm
  · rw [←interval (by omega : 2≤l+a)]
    exact sums_mono hu
  intro m hm
  rw [mem_Icc] at hm
  apply sums_mono hs
  rcases lt_or_ge m (l+a) with h|h
  · exact low_cover ha hl hb hm.1 h
  exact high_cover ha hl hb h (by omega)

end Turn.Full

end Directions
