/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleResidence

/-!
# Paying for a family of nearby physical sightings with one residence time
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {a' : ℝ}

/-- This is one plus the distance between the two genuine slope indices. -/
def length (P : Finset ℂ) (e : ℂ × ℂ) (y : ℂ) :=
  let d := tick P e.1 e.2
  let t := tick P e.1 y
  (t-d)+(d-t)+1

def served (P : Finset ℂ) (S C K : ℕ) (α : ℝ) (f : ℂ × ℂ) :=
  P.offDiag.filter fun e => Short P K e ∧ e.1 = f.1 ∧
    length P f e.2*S ≤ C*visits P S α f

theorem served_count (hc : Rank.Projection.Clean P) (hs : 0 < S) (C K : ℕ)
    (α : ℝ) (f : ℂ × ℂ) :
    (served P S C K α f).card*S ≤ 2*K*C*visits P S α f := by
  let d := tick P f.1 f.2
  let V := visits P S α f
  let R := C*V/S
  let J := Ico (d-R) (d+R)
  have hJ : J.card ≤ 2*R := by
    unfold J
    rw [Nat.card_Ico]
    omega
  have he (e) (h : e ∈ served P S C K α f) : Short P K e := (mem_filter.mp h).2.1
  have hz (e) (h : e ∈ served P S C K α f) : blockKey P 0 e ∈ ({(f.1,0)} : Finset (ℂ × ℕ)) := by
    have h₁ := (mem_filter.mp h).2.2.1
    simp [blockKey,h₁]
  have hj (e) (h : e ∈ served P S C K α f) : tick P e.1 e.2%0 ∈ J := by
    obtain ⟨_,_,hf,ht⟩ := mem_filter.mp h
    have hh : length P f e.2 ≤ R := (Nat.le_div_iff_mul_le hs).mpr ht
    rw [Nat.mod_zero,hf]
    dsimp [length] at hh
    unfold J d
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have h := charge hc he hz hj
  rw [card_singleton,one_mul] at h
  calc
    _ ≤ K*(2*R)*S := Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ hJ))
    _ = 2*K*(R*S) := by ring
    _ ≤ 2*K*(C*V) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ = _ := by unfold V;ring

/-- A triple witness needs a physical partner, a third point at a fixed
ratio, and a residence time at least a constant times the observation
distance times the rank tolerance. -/
def persistent (P : Finset ℂ) (S C : ℕ) (α : ℝ) :=
  P.offDiag.filter fun e => ∃ u ∈ P, e.1 ≠ u ∧ Rich.combine (1-α) α (e.1,u) ∈ P ∧
    length P (e.1,u) e.2*S ≤ C*visits P S α (e.1,u)

theorem persistent_cover (P : Finset ℂ) (S C K : ℕ) (α : ℝ) :
    persistent P S C α ⊆ Rich.richPairs P K ∪ (Rich.triples P α).biUnion (served P S C K α) := by
  intro e h
  obtain ⟨he,u,hu,_,hz,hv⟩ := mem_filter.mp h
  by_cases hk : K ≤ Rich.occupancy P e.1 e.2
  · exact mem_union_left _ (mem_filter.mpr ⟨he,hk⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨(e.1,u),
    mem_filter.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp he).1,hu⟩,hz⟩,
    mem_filter.mpr ⟨he,⟨he,lt_of_not_ge hk⟩,rfl,hv⟩⟩)

theorem payment (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (C K : ℕ) (α : ℝ) :
    (persistent P S C α).card*S ≤ (Rich.richPairs P K).card*S +
      2*K*C * ∑ e ∈ Rich.triples P α, visits P S α e := by
  have h := (card_le_card (persistent_cover P S C K α)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  apply (Nat.mul_le_mul_right S h).trans
  rw [add_mul,sum_mul,mul_sum]
  exact Nat.add_le_add_left (sum_le_sum fun f _ => served_count hc hs C K α f) _

end Directions.BandGap.Lift.Angles
