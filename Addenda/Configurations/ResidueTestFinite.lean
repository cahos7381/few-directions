module

public import Addenda.Results.JamisonSlopeCopy

/-!
# Integer tests for periods and adjacent missing endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Residue

open Wiring Turn Phase Shapes Turn.Copy
variable {A B C : Finset ℕ} {P S T : Finset ℂ} {x y z : ℂ}
    {u n m i j k l N J s t b : ℕ} {F : PlaneMap}


def labels (N : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.offDiag.image (fun p => (p.1+p.2)%N)

def hits (N : ℕ) (A : Finset ℕ) (s : ℕ) :=
  A.filter fun x => ∃ y∈A,x≠y ∧ (x+y)%N=s

def gap (N s t : ℕ) := (t+N-s)%N

abbrev neighbors (N : ℕ) (B : Finset ℕ) (s t : ℕ) :=
  s≠t ∧ ((∀ u∈B,u≠s → u≠t → gap N s t<gap N s u) ∨
    (∀ u∈B,u≠s → u≠t → gap N s u<gap N s t))

abbrev row (N : ℕ) (A : Finset ℕ) (k : ℕ) :=
  ∃ s∈labels N A,∃ t∈labels N A, neighbors N (labels N A) s t ∧
    (hits N A s).card+(hits N A t).card+k=2*A.card

abbrev primitive (N : ℕ) (A : Finset ℕ) :=
  ∀ J∈range N,0<J → ∃ x∈A,(J*x)%N≠0

def checkOrder (n m k N : ℕ) : Bool :=
  decide (0<N ∧ ∃ A∈(range N).powersetCard n,0∈A ∧ primitive N A ∧
    (labels N A).card=m ∧ row N A k)

def checkSome (n m k : ℕ) : Bool :=
  (List.range (AngleGrid.ceilingSize n+1)).any (fun N => checkOrder n m k N)

theorem checkOrder_iff :
    checkOrder n m k N=true ↔ 0<N ∧ ∃ A⊆range N,A.card=n ∧ 0∈A ∧ primitive N A ∧
      (labels N A).card=m ∧ row N A k := by
  simp only [checkOrder,decide_eq_true_eq,mem_powersetCard,and_assoc]

theorem checkSome_iff :
    checkSome n m k=true ↔ ∃ N,N≤AngleGrid.ceilingSize n ∧ checkOrder n m k N=true := by
  simp only [checkSome,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]

theorem mem_labels : s∈labels N A ↔ ∃ x∈A,∃ y∈A,x≠y ∧ (x+y)%N=s := by
  rw [labels,mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,hp,h⟩
    obtain ⟨hx,hy,he⟩ := mem_offDiag.mp hp
    exact ⟨x,hx,y,hy,he,h⟩
  rintro ⟨x,hx,y,hy,he,h⟩
  exact ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,he⟩,h⟩

theorem label_lt (hN : 0<N) (hs : s∈labels N A) : s<N := by
  obtain ⟨_,_,_,_,_,rfl⟩ := mem_labels.mp hs
  exact Nat.mod_lt _ hN

end Turn.Residue

end Directions
