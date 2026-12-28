module

public import Directions.Occupancy.SweepSigns

/-!
# From a bounded number of sign cuts to bounded variation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {x y a b c u v w r s : ℝ} {i j m n : ℕ}

def steps (B : Finset ℝ) (x : ℝ) :=
  (B.filter (· ≤ x)).card + (B.filter (· < x)).card

theorem steps_mono (B : Finset ℝ) : Monotone (steps B) := by
  intro x y h
  exact Nat.add_le_add
    (card_le_card (by
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1,le_trans (mem_filter.mp hz).2 h⟩))
    (card_le_card (by
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_of_lt_of_le (mem_filter.mp hz).2 h⟩))

theorem uncut_of_steps {B : Finset ℝ} (h : x ≤ y) (hs : steps B x = steps B y) : Uncut B x y := by
  have h₁ : B.filter (· ≤ x) ⊆ B.filter (· ≤ y) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,le_trans (mem_filter.mp hz).2 h⟩
  have h₂ : B.filter (· < x) ⊆ B.filter (· < y) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_of_lt_of_le (mem_filter.mp hz).2 h⟩
  have := card_le_card h₁
  have := card_le_card h₂
  unfold steps at hs
  have ha := eq_of_subset_of_card_le h₁ (by omega)
  have hb := eq_of_subset_of_card_le h₂ (by omega)
  intro z hz
  have hc : z ≤ x ↔ z ≤ y := by
    simpa only [mem_filter,hz,true_and] using (show z ∈ B.filter (· ≤ x) ↔ z ∈ B.filter (· ≤ y) by rw [ha])
  have hd : z < x ↔ z < y := by
    simpa only [mem_filter,hz,true_and] using (show z ∈ B.filter (· < x) ↔ z ∈ B.filter (· < y) by rw [hb])
  exact ⟨by rw [sub_neg,sub_neg,←not_le,←not_le,hc],by rw [sub_pos,sub_pos,hd]⟩

theorem crossings {P : ℝ → Prop} [DecidablePred P]
    (h : Guard m (fun x y => P x ↔ P y)) {X : ℕ → ℝ} (hx : Monotone X) (n : ℕ) :
    travel (fun t => if P (X t) then 1 else 0) n ≤ 2*m := by
  obtain ⟨B,hb,h⟩ := h
  let f := fun t => if P (X t) then 1 else 0
  have hh (i : ℕ) : gap (f i) (f (i+1)) + steps B (X i) ≤ steps B (X (i+1)) := by
    have he := hx (Nat.le_succ i)
    rcases (steps_mono B he).eq_or_lt with ht|ht
    · have hp := h _ _ he (uncut_of_steps he ht)
      simp [f,hp,gap_refl,ht]
    change steps B (X i) < steps B (X (i+1)) at ht
    unfold f gap
    split_ifs <;> omega
  have ht : travel f n ≤ steps B (X n) := by
    induction n with
    | zero => simp [travel]
    | succ n ih =>
      have := hh n
      rw [show travel f (n+1) = travel f n + gap (f n) (f (n+1)) from sum_range_succ ..]
      omega
  apply ht.trans
  unfold steps
  rw [two_mul]
  exact Nat.add_le_add ((card_filter_le ..).trans hb) ((card_filter_le ..).trans hb)

end Sweep

end Directions
