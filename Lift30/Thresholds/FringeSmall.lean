/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FringeAdjacent

/-!
# The complete small-order endpoint list at a deficit of three
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


def Tiny (h n m : ℕ) : Prop :=
  h=1 ∨ (h=2 ∧ n+m=3) ∨ (h=3 ∧ 2≤n ∧ 2≤m) ∨
    (h=4 ∧ ((n=4 ∧ (m=2 ∨ m=3)) ∨ (m=4 ∧ (n=2 ∨ n=3))))

def HexEnd (n : ℕ) (Q : Prop) : Prop :=
  n=2 ∨ n=3 ∨ (n=4 ∧ Q)

theorem tiny_test (ha : End h n i) (hb : End h m j) (hh : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=6) :
    h+i+j+2*d+3=2*n+2*m ↔ d=0 ∧
      (Tiny h n m ∨ (h=6 ∧
        ((n=6 ∧ HexEnd m (j=5)) ∨ (m=6 ∧ HexEnd n (i=5))))) := by
  obtain ⟨⟨_,_,_,_,_⟩,_,_,_⟩ := ha
  obtain ⟨⟨_,_,_,_,_⟩,_,_,_⟩ := hb
  unfold Tiny HexEnd
  rcases hh with rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega

def SmallEnd (P : Finset ℂ) (a g : ℂ) (h k : ℕ) : Prop :=
  Tiny h (tip P a h).card (tip P (a*g^(k+1)) h).card ∨
  (h=6 ∧ (((tip P a 6).card=6 ∧ HexEnd (tip P (a*g^(k+1)) 6).card
    (AdjacentGap (tip P (a*g^(k+1)) 6) (a*g^(k+1)))) ∨
    ((tip P (a*g^(k+1)) 6).card=6 ∧ HexEnd (tip P a 6).card (AdjacentGap (tip P a 6) a))))

theorem hex_test (ha : ‖a‖=1) :
    HexEnd (tip P a 6).card ((products (tip P a 6)).card=5) ↔
    HexEnd (tip P a 6).card (AdjacentGap (tip P a 6) a) := by
  unfold HexEnd
  exact or_congr Iff.rfl (or_congr Iff.rfl
    (and_congr_right fun hn => adjacent_iff ha inter_subset_right hn))

theorem Fringe.small (o : Fringe P a g h k) (hk : 2≤k)
    (hh : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=6) :
    (codes P).card+3=2*P.card ↔ Border P a g h k ∧ SmallEnd P a g h k := by
  rw [o.balance,tiny_test (from_tip o.frame.anchor o.frame.pos o.first)
    (from_tip (o.frame.coord_unit _) o.frame.pos o.last) hh,SmallEnd]
  have he : inside P a g h k=0 ↔ Border P a g h k := by
    refine ⟨o.border hk,?_⟩
    intro b
    have := o.population
    have := b.population
    omega
  rw [he]
  exact and_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun hh => by
    subst h
    rw [hex_test o.frame.anchor,hex_test (o.frame.coord_unit _)]))

def SmallStack (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  ∃ a g h k, Border P a g h k ∧ Compatible K h g ∧ SmallEnd P a g h k

theorem SmallStack.result (v : SmallStack K P) :
    UnitSet P ∧ Over K P ∧ (codes P).card+3=2*P.card := by
  obtain ⟨a,g,h,k,o,hg,hh⟩ := v
  have ho : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=6 := by
    unfold SmallEnd Tiny at hh
    omega
  have hf : Fringe P a g h k := .inr o
  exact ⟨o.unit,hg.over (unit_ne o.frame.anchor) o.sub,(hf.small o.length ho).mpr ⟨o,hh⟩⟩

theorem outer_small (hb : OrderBound K 6) (hn : 25≤P.card) :
    Outer K P 3 ↔ SmallStack K P := by
  refine ⟨?_,fun o => (outer_iff hb (by omega) (by decide)).mp o.result⟩
  rintro ⟨a,g,h,k,o,hg,he⟩
  have hp := hg.over (unit_ne o.frame.anchor) o.sub
  have hk := o.length (five_phases o.unit hp hb (by omega))
  obtain ⟨hr,hl⟩ := (o.small hk (hg.orders hb o.frame.pos)).mp (o.test.mpr he)
  exact ⟨_,_,_,_,hr,hg,hl⟩

end Directions.BandGap.Lift.Drop.Gram.Three
