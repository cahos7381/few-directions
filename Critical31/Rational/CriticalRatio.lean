/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalRanks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Staircase bounds and equality for positive ratio sets. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

structure Ratios (E F V : Finset ℝ) : Prop where
  num : E.Nonempty
  den : F.Nonempty
  pos : ∀ x ∈ E, 0 < x
  positive : ∀ y ∈ F, 0 < y
  hit : ∀ x ∈ E, ∀ y ∈ F, x / y ∈ V

structure Saturated (E F V : Finset ℝ)  : Prop extends Ratios E F V where
  full : V.card + 1 = E.card + F.card

theorem staircase (hy : 0 < y) (hx : 0 < x)
    (h₁ : ∀ a ∈ A, a/y ∈ V)
    (h₂ : ∀ b ∈ B, x/b ∈ V)
    (h₃ : ∀ a ∈ A, ∀ b ∈ B, a/y ≠ x/b) :
    A.card + B.card ≤ V.card := by
  let X := A.image (fun a => a/y)
  let Y := B.image (fun b => x/b)
  have hc := card_le_card (union_subset (image_subset_iff.mpr h₁) (image_subset_iff.mpr h₂))
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,he⟩ := mem_image.mp hw
    exact h₃ a ha b hb he.symm
  have ht : Function.Injective (fun b : ℝ => x/b) := by
    intro a b he
    simpa only [div_eq_mul_inv,mul_right_inj' hx.ne',inv_inj] using he
  rw [card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ he => (div_left_inj₀ hy.ne').mp he),
    card_image_of_injective _ ht] at hc
  exact hc

namespace Ratios

theorem below (h : Ratios E F V) (hx : x ∈ E) (hy : y ∈ F) :
    idx E x + revIdx F y ≤ idx V (x/y) := by
  let m := E.min' h.num
  have hm : m ∈ E := min'_mem E h.num
  have lt (b : ℝ) (hb : b ∈ F.filter (y < ·)) (a : ℝ) (ha : a ∈ E) : m/b < a/y :=
    (div_lt_div_of_pos_left (h.pos m hm) (h.positive y hy) (mem_filter.mp hb).2).trans_le
      (div_le_div_of_nonneg_right (min'_le E a ha) (h.positive y hy).le)
  apply staircase (h.positive y hy) (h.pos m hm)
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h.hit a ha y hy,(div_lt_div_iff_of_pos_right (h.positive y hy)).mpr he⟩
  · intro b hb
    exact mem_filter.mpr ⟨h.hit m hm b (mem_filter.mp hb).1,lt b hb x hx⟩
  exact fun a ha b hb => (lt b hb a (mem_filter.mp ha).1).ne'

theorem above (h : Ratios E F V) (hx : x ∈ E) (hy : y ∈ F) :
    revIdx E x + idx F y ≤ revIdx V (x/y) := by
  let m := E.max' h.num
  have hm : m ∈ E := max'_mem E h.num
  have lt (b : ℝ) (hb : b ∈ F.filter (· < y)) (a : ℝ) (ha : a ∈ E) : a/y < m/b :=
    (div_le_div_of_nonneg_right (le_max' E a ha) (h.positive y hy).le).trans_lt
      (div_lt_div_of_pos_left (h.pos m hm) (h.positive b (mem_filter.mp hb).1) (mem_filter.mp hb).2)
  apply staircase (h.positive y hy) (h.pos m hm)
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h.hit a ha y hy,(div_lt_div_iff_of_pos_right (h.positive y hy)).mpr he⟩
  · intro b hb
    exact mem_filter.mpr ⟨h.hit m hm b (mem_filter.mp hb).1,lt b hb x hx⟩
  exact fun a ha b hb => (lt b hb a (mem_filter.mp ha).1).ne

theorem card (h : Ratios E F V) : E.card + F.card ≤ V.card + 1 := by
  obtain ⟨x,hx⟩ := h.num
  obtain ⟨y,hy⟩ := h.den
  have := h.above hx hy
  have := h.below hx hy
  have := idx_add hx
  have := idx_add hy
  have := idx_add (h.hit _ hx _ hy)
  omega

end Ratios

namespace Saturated

theorem rank (h : Saturated E F V) (hx : x ∈ E) (hy : y ∈ F) :
    idx V (x/y) = idx E x + revIdx F y := by
  have := h.above hx hy
  have := h.below hx hy
  have := idx_add hx
  have := idx_add hy
  have := idx_add (h.hit _ hx _ hy)
  have := h.full
  omega

theorem rank' (h : Saturated E F V) (hi : i < E.card) (hj : j < F.card) :
    idx V (value E i / value F j) + j + 1 = i + F.card := by
  rw [h.rank (value_mem hi) (value_mem hj),value_idx hi]
  have hh := idx_add (value_mem hj)
  rw [value_idx hj] at hh
  omega

theorem repr (h : Saturated E F V) (hz : z ∈ V) : ∃ x ∈ E, ∃ y ∈ F, z = x / y := by
  have hm := card_pos.mpr h.num
  have hn := card_pos.mpr h.den
  have hh := h.full
  have hr := idx_lt hz
  let i := min (idx V z) (E.card - 1)
  let j := i + F.card - 1 - idx V z
  have hi : i < E.card := by unfold i;omega
  have hj : j < F.card := by unfold j i;omega
  have he := h.rank' hi hj
  exact ⟨_,value_mem hi,_,value_mem hj,idx_inj hz (h.hit _ (value_mem hi) _ (value_mem hj))
    (by unfold j i at *;omega)⟩

theorem pos_all (h : Saturated E F V) (hz : z ∈ V) : 0 < z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h.repr hz
  exact div_pos (h.pos _ hx) (h.positive _ hy)

end Saturated

end Directions.Critical
