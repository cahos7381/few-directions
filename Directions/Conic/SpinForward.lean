module

public import Directions.Conic.SpinChain

/-!
# Orient each adjacent pair in the intermediate order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}

variable {σ : ℂ → ℕ}

theorem chain_iff (hP : Regular P) : (x,y)∈chain P i ↔ Edge P i x y ∨ Edge P (i+1) x y := by
  rw [chain,mem_union,mem_links hP,mem_links hP]

theorem chain_vertices (hP : Regular P) (ha : (x,y)∈chain P i) : x∈P ∧ y∈P := by
  rcases (chain_iff hP).mp ha with h|h <;> exact ⟨h.fst,h.snd⟩

theorem chain_swap (hP : Regular P) (ha : (x,y)∈chain P i) : (y,x)∈chain P i :=
  (chain_iff hP).mpr (((chain_iff hP).mp ha).imp Edge.flip Edge.flip)

def Ruler (P : Finset ℂ) (i : ℕ) (σ : ℂ → ℕ) :=
  ∀ ⦃x y⦄, (x,y)∈chain P i → σ x+1=σ y ∨ σ y+1=σ x

theorem ruler (hP : Regular P) (i : ℕ) : Ruler P i (slot P i) := by
  intro x y he
  change (Wiring.lower P (i+1) x).card+1=(Wiring.lower P (i+1) y).card ∨
    (Wiring.lower P (i+1) y).card+1=(Wiring.lower P (i+1) x).card
  rcases (chain_iff hP).mp he with h|h <;>
    have hx := hP.swap h <;>
    have hy := hP.swap h.flip <;>
    unfold place at * <;> omega

def forward (P : Finset ℂ) (i : ℕ) (σ : ℂ → ℕ) :=
  (chain P i).filter fun e => σ e.1+1=σ e.2

theorem forward_tally (hP : Regular P) (hs : Ruler P i σ) :
    2*(forward P i σ).card+vacancies P i=2*P.card := by
  let B := forward P i σ
  have he : (chain P i).filter (fun e => ¬σ e.1+1=σ e.2) = B.image Prod.swap := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨h,hn⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨chain_swap hP h,(hs h).resolve_left hn⟩,rfl⟩
    intro h
    obtain ⟨⟨a,b⟩,ha,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨ha,hh⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨chain_swap hP ha,by dsimp at *;omega⟩
  have hc := card_filter_add_card_filter_not (s:=chain P i) (fun e => σ e.1+1=σ e.2)
  rw [he,card_image_of_injective _ (Function.LeftInverse.injective Prod.swap_swap)] at hc
  change (forward P i σ).card+B.card=_ at hc
  rw [two_mul,show forward P i σ=B from rfl,show B.card+B.card=(chain P i).card from hc]
  exact chain_tally hP _

end Turn

end Directions
