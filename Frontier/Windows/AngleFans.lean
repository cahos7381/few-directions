/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleSides

/-!
# Density in the actual interval between two observed rays
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)}

def label (P : Finset ℂ) (e : ℂ × ℂ) := tick P e.1 e.2

def blind (P : Finset ℂ) (q : ℕ) (E : Finset (ℂ × ℂ)) :=
  P.biUnion fun x => leftRare (slopeSet P).card q (fan E x) (label P) ∪
    rightRare (slopeSet P).card q (fan E x) (label P)

theorem label_bound (h : e ∈ P.offDiag) : label P e < (slopeSet P).card := by
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
  exact (show Wiring.Edge P (label P e) e.1 e.2 from ⟨hx,hy,hxy,rfl⟩).bound

theorem blind_bound (he : E ⊆ P.offDiag) (q : ℕ) :
    q*(blind P q E).card ≤ 2*P.card*(lines P).card := by
  apply (Nat.mul_le_mul_left q card_biUnion_le).trans
  rw [mul_sum]
  apply le_trans (b:=∑ _ ∈ P, 2*(slopeSet P).card)
  · apply sum_le_sum
    intro x _
    have h (e) (h : e ∈ fan E x) : label P e < (slopeSet P).card :=
      label_bound (he (mem_filter.mp h).1)
    apply (Nat.mul_le_mul_left _ (card_union_le ..)).trans
    rw [mul_add,two_mul]
    exact Nat.add_le_add (leftRare_bound h q) (rightRare_bound h q)
  rw [sum_const,smul_eq_mul,←mul_assoc,mul_comm P.card 2,card_lines]
  exact Nat.mul_le_mul_left _ card_image_le

def corridor (P : Finset ℂ) (x y u : ℂ) :=
  Icc (min (tick P x y) (tick P x u)) (max (tick P x y) (tick P x u))

def train (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (x y u : ℂ) :=
  (fan E x).filter fun e => label P e ∈ corridor P x y u

theorem train_count (he : (x,y) ∈ E) (h : (x,y) ∉ blind P q E)
    (hx : x ∈ P) (hu : u ∈ P) (hne : x ≠ u) :
    length P (x,u) y ≤ q*(train P E x y u).card := by
  let d := tick P x u
  let t := tick P x y
  have hd := (show Wiring.Edge P d x u from ⟨hx,hu,hne,rfl⟩).bound
  have hh : (x,y) ∈ fan E x := mem_filter.mpr ⟨he,rfl⟩
  have h₁ : length P (x,u) y = (corridor P x y u).card := by
    rw [corridor,Nat.card_Icc]
    change (t-d)+(d-t)+1 = max t d+1-min t d
    omega
  rw [h₁]
  by_contra! hh'
  apply h
  apply mem_biUnion.mpr
  refine ⟨x,hx,?_⟩
  rcases le_total t d with he|he
  · apply mem_union_right
    refine mem_filter.mpr ⟨hh,d,hd,he,?_⟩
    have ht : corridor P x y u = Icc t d := by
      exact congrArg₂ Icc (min_eq_left he) (max_eq_right he)
    unfold train at hh'
    rw [ht] at hh'
    exact hh'
  apply mem_union_left
  refine mem_filter.mpr ⟨hh,d,hd,he,?_⟩
  have ht : corridor P x y u = Icc d t := by
    exact congrArg₂ Icc (min_eq_right he) (max_eq_left he)
  unfold train at hh'
  rw [ht] at hh'
  exact hh'

theorem corridor_slope (ht : t < (slopeSet P).card) (hd : i < (slopeSet P).card)
    (hj : j ∈ Icc (min t i) (max t i)) :
    |tilt P j - tilt P t| ≤ |tilt P i - tilt P t| := by
  have hm (b c : ℕ) (h : b ≤ c) (hc : c < (slopeSet P).card) :
      tilt P b ≤ tilt P c := by
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    exact (tilt_strict h hc).le
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  rcases le_total i t with h|h
  · have h₁ := hm i j (by omega) (by omega)
    have h₂ := hm j t (by omega) ht
    exact abs_le.mpr ⟨by linarith [neg_le_abs (tilt P i-tilt P t)],
      by linarith [abs_nonneg (tilt P i-tilt P t)]⟩
  have h₁ := hm t j (by omega) (by omega)
  have h₂ := hm j i (by omega) hd
  exact abs_le.mpr ⟨by linarith [abs_nonneg (tilt P i-tilt P t)],
    by linarith [le_abs_self (tilt P i-tilt P t)]⟩

end Directions.BandGap.Lift.Angles
