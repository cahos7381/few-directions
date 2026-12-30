module

public import Lift30.Background.Rigidity.QuadSumSlack

/-!
# Six disjoint configurations of the three isolated labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Parts

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank Turn.Three
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def zone (N t : ℕ) (L : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → Prop) :=
  area N fun i j k v => budget N t i j k v ∧ L i k ∧ R i j v

theorem zone_mem {L : ℕ → ℕ → Prop} {R : ℕ → ℕ → ℕ → Prop} :
    (i,j,k,v)∈zone N t L R ↔ budget N t i j k v ∧ L i k ∧ R i j v := by
  rw [zone,area_mem]
  refine ⟨fun h => h.2.2.2.2,fun h => ?_⟩
  have := h.1
  unfold budget at this
  exact ⟨by omega,by omega,by omega,by omega,h⟩

def A₁ (t i k : ℕ) := t-1+i≤k
def A₂ (i k : ℕ) := k+2≤ i
def B₁ (t _i j v : ℕ) := t+j≤v
def B₂ (t i j v : ℕ) := t-2+v≤j ∧ j+3≤t+i+v
def B₃ (t i j v : ℕ) := 2*t-2+i+v≤j

theorem split_last (ht : 3≤t) (N : ℕ) (L : ℕ → ℕ → Prop) :
    (zone N t L (Right t)).card=(zone N t L (B₁ t)).card+
      ((zone N t L (B₂ t)).card+(zone N t L (B₃ t)).card) := by
  let D := fun i j v => B₂ t i j v ∨ B₃ t i j v
  have h : (zone N t L D).card=(zone N t L (B₂ t)).card+(zone N t L (B₃ t)).card := by
    apply split_region
    · intro i j k v
      simp only [zone_mem,D]
      tauto
    intro i j k v h h'
    have hx := (zone_mem.mp h).2.2
    have hy := (zone_mem.mp h').2.2
    unfold B₂ at hx
    unfold B₃ at hy
    omega
  rw [←h]
  apply split_region
  · intro i j k v
    simp only [zone_mem,D,Right,B₁,B₂,B₃]
    tauto
  intro i j k v h h'
  have hx := (zone_mem.mp h).2.2
  have hy := (zone_mem.mp h').2.2
  unfold B₁ at hx
  unfold D B₂ B₃ at hy
  omega

theorem split_all (ht : 3≤t) (N : ℕ) :
    (domain N t).card=(zone N t (A₁ t) (B₁ t)).card+
      ((zone N t (A₁ t) (B₂ t)).card+(zone N t (A₁ t) (B₃ t)).card)+
      ((zone N t A₂ (B₁ t)).card+
      ((zone N t A₂ (B₂ t)).card+(zone N t A₂ (B₃ t)).card)) := by
  rw [←split_last ht,←split_last ht]
  apply split_region
  · intro i j k v
    simp only [domain_mem,zone_mem,Left,A₁,A₂]
    tauto
  intro i j k v h h'
  have hx := (zone_mem.mp h).2.1
  have hy := (zone_mem.mp h').2.1
  unfold A₁ at hx
  unfold A₂ at hy
  omega

end Turn.Parts

end Directions
