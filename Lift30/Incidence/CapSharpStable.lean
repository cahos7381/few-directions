/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpRigid
public import Lift30.Incidence.ElekesLinear
public import Lift30.Incidence.CapConic

/-!
# Common normal form for the two maximal exception counts

The parameter e records whether the centre is present.  Its contribution
to the point count is one, and its contribution to the direction count is zero.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim
variable {P A : Finset ℂ} {D h e : ℕ}

def cost (A : Finset ℂ) (D h : ℕ) := (roots h \ A).card + (D-1)*imbalance A

structure Normal (P A : Finset ℂ) (D h e : ℕ) : Prop where
  layer : Layered P A D h
  extreme : Extreme P A D h
  size : P.card = A.card + 2*(D-1) + e
  center : 0 ∈ P ↔ e=1

namespace Normal

theorem twin (g : Normal P A D h e) : twincount P A D = D-1 := by
  rw [twincount,g.extreme.outer]
  omega

theorem deficit (g : Normal P A D h e) :
    peak A D h + 10*(D-1) ≤ (lines P).card + 29*(D-1)^2 := by
  have hc := g.layer.sandwich.1
  rw [estimate,g.twin,←card_lines] at hc
  have hs : A.card ≤ (both A).card := card_le_card subset_union_left
  rw [peak,← Nat.add_sub_of_le hs,←imbalance,mul_add]
  omega

theorem budget (g : Normal P A D h e) :
    cost A D h + 7*(D-1) + D*P.card ≤ (lines P).card + 30*(D-1)^2 + 1 ∧
      imbalance A ≤ 30*(D-1)-6 := by
  have hc := g.layer.budget
  rw [g.twin] at hc
  exact ⟨hc,g.layer.asymmetry⟩

theorem identity (g : Normal P A D h e) :
    peak A D h + D^2 + D*e = D*P.card + 1 + cost A D h := by
  have hs : A.card ≤ (both A).card := card_le_card subset_union_left
  have ht := card_sdiff_add_card_eq_card g.layer.layer.sub
  rw [card_roots g.layer.pos] at ht
  rw [peak,cost,g.size,← Nat.add_sub_of_le hs,←imbalance]
  have hd := g.layer.two
  generalize hk : D-1 = k
  rw [show D = k+1 by omega]
  linear_combination -ht

theorem gap (g : Normal P A D h e) {δ : ℕ}
    (hd : (lines P).card + δ = peak A D h) :
    δ + 10*(D-1) ≤ 29*(D-1)^2 ∧ cost A D h + D*P.card + 1 =
      (lines P).card + δ + D^2 + D*e := by
  have := g.deficit
  have := g.identity
  omega

end Normal

/-- In the case e=0 assume general position. In the case e=1 the result
applies with no line bound once the chief conic is supplied. -/
theorem normalize (ha : ArbitraryChief P D) (hd : 2 ≤ D)
    (hn : 9000000*D^7 ≤ P.card) (hm : (lines P).card ≤ D*P.card)
    (hc : (e=0 ∧ General P) ∨ e=1)
    (he : ∀ A ⊆ P, OnConic A → A.card + 2*(D-1) + e ≤ P.card) :
    ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ), Normal (P.image F) A D h e := by
  obtain ⟨B,hb,hg,hq,ht,_⟩ := ha
  have hD : D ≤ D^7 := Nat.le_self_pow (by decide) _
  obtain ⟨F,A,h,b⟩ := principal_regular hd hn hm ⟨B,hb,hg,hq,by omega⟩
    (fun Y hy hq => le_trans (Nat.le_add_right _ e) (he Y hy hq))
  have hs := image_mono F.symm b.main.sub
  rw [image_affine_symm] at hs
  have hl := he _ hs (b.main.conic.image_affine F.symm)
  rw [card_image_of_injective _ F.symm.injective,← card_image_of_injective P F.injective] at hl
  have hv := card_sdiff_add_card_eq_card b.main.sub
  have hu := b.main.bound
  refine ⟨F,A,h,?_⟩
  rcases hc with ⟨rfl,hg⟩|rfl
  · obtain ⟨hz,hc,hf,_⟩ := b.data.2.2.2 (hg.image_affine F)
    have hz' : 0 ∉ P.image F \ A := fun hh => hz (mem_sdiff.mp hh).1
    refine ⟨b,⟨b.pos,b.even,b.layer,b.main.sub,b.main.offCurve,hf,?_⟩,by omega,by simp [hz]⟩
    rwa [erase_eq_of_notMem hz']
  obtain ⟨hz,hf,_⟩ := b.data.2.2.1 (by omega)
  have hz' := (mem_sdiff.mp hz).1
  have h₀ := card_erase_add_one hz
  exact ⟨b,⟨b.pos,b.even,b.layer,b.main.sub,b.main.offCurve,hf,by omega⟩,by omega,by simp [hz']⟩

end Directions.BandGap.Lift.CapSharp
