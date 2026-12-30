module

public import Lift30.Background.Groups.BasisCover

/-!
# A single extra endpoint handles even target lengths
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

theorem core (ha : 3≤a) (hs : 2*a+b≤n) (hd : n≤d)
    (hh : d+3≤3*a+b*a) :
    ∃ A, range a⊆A ∧ Ico (d-a) d⊆A ∧ A⊆range d ∧ A.card=n ∧ sums A=Icc 1 (2*d-3) := by
  have hl : a≤d-a := by omega
  have he : d-a+a=d := by omega
  have hu : strip a b (d-a)⊆range d := by
    simpa only [he] using strip_sub (b:=b) (by omega : 2≤a) hl
  obtain ⟨A,hA,hB,hC⟩ := exists_subsuperset_card_eq hu
    ((strip_card ..).trans hs) ((card_range d).symm ▸ hd)
  refine ⟨A,low_sub.trans hA,?_,hB,hC,?_⟩
  · have := (high_sub (a:=a) (b:=b) (l:=d-a)).trans hA
    rwa [he] at this
  have := covered ha hl (by omega) hA (show A⊆range (d-a+a) by rwa [he])
  rwa [he] at this

theorem extend (ha : 3≤a) (hd : a≤d) (hs : A⊆range d) (ht : Ico (d-a) d⊆A)
    (he : sums A=Icc 1 (2*d-3)) : sums (insert (d+1) A)=Icc 1 (2*d) := by
  rw [sums_insert (show d+1∉A from fun h => by have := mem_range.mp (hs h);omega),he]
  ext i
  rw [mem_union,mem_Icc,mem_image,mem_Icc]
  constructor
  · rintro (h|⟨j,hj,rfl⟩)
    · omega
    have := mem_range.mp (hs hj)
    omega
  intro h
  by_cases hi : i≤2*d-3
  · exact .inl ⟨h.1,hi⟩
  exact .inr ⟨i-(d+1),ht (mem_Ico.mpr (by omega)),by omega⟩

end Turn.Full

end Directions
