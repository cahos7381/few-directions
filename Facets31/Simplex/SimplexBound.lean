/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexSlice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A E : Finset V} {v : Fin d → V}

/-- A conversion between the two forms of the continuous estimate. -/
theorem cap_lt (d : ℕ) (hy : 1 ≤ y) (hyz : y < z) : cap d y < cap d z := by
  apply div_lt_div_of_pos_right _ (by positivity)
  have yp : 0 < y := by linarith
  exact mul_lt_mul (by linarith) (rise_le d yp hyz.le) (rise_pos d yp) (by linarith)

private theorem layer_estimate (hd : 0 < d) {w : Fin (d+1) → V}
    (hw : LinearIndependent ℚ w)
    (ih : ∀ {L B : Finset V} {u : ℝ}, Covers L B (w ∘ Fin.succ) →
      1 ≤ u → rise d u ≤ (L.card:ℝ) → rise d (u+1) - rise d u ≤ (B.card:ℝ))
    (h : Covers A E w) (hz : 1 ≤ z) (he : rise d z = (E.card:ℝ)) :
    (A.card:ℝ) ≤ cap d z := by
  induction A using Finset.strongInductionOn generalizing E z with
  | _ A ihA =>
    by_cases ha : A.Nonempty
    · obtain ⟨L, B, R, T, hl, hr, hA, hE, hlt, hb, ht⟩ := h.split hw ha
      have hl₁ : 1 ≤ (L.card:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr hl)
      have hlt' : (L.card:ℝ) ≤ T.card := by exact_mod_cast hlt
      obtain ⟨u, hu, hL⟩ := exists_rise hd hl₁
      obtain ⟨y, hy, hT⟩ := exists_rise hd (hl₁.trans hlt')
      have huy : u ≤ y := (rise_le_iff hd (by linarith) (by linarith)).mp (by linarith)
      have hb' := ih hb hu hL.le
      have hE' : (B.card:ℝ) + T.card = E.card := by exact_mod_cast hE
      have hA' : (L.card:ℝ) + R.card = A.card := by exact_mod_cast hA
      have hR := ihA R hr ht hy hT
      have hstep := cap_layer hd hu huy hz
        (show rise d (u+1) - rise d u ≤ rise d z - rise d y by linarith)
      linarith only [hA', hR, hL, hstep]
    · rw [not_nonempty_iff_eq_empty.mp ha, card_empty, Nat.cast_zero]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hz) (rise_pos d (by linarith : 0 < z)).le)
        (by positivity)

/-- The forward boundary of a rationally independent simplex. This continuous
binomial bound is exact at the sizes of complete discrete simplices. -/
theorem Covers.binomial (h : Covers A E v) (hd : 0 < d) (hv : LinearIndependent ℚ v)
    (hx : 1 ≤ x) (ha : rise d x ≤ (A.card:ℝ)) :
    rise d (x+1) - rise d x ≤ (E.card:ℝ) := by
  have ha' : A.Nonempty := card_pos.mp (by
    exact_mod_cast (rise_pos d (by linarith : 0 < x)).trans_le ha)
  induction d, hd using Nat.le_induction generalizing A E x with
  | base =>
    have hpos : 1 ≤ (E.card:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr (h.nonempty hv ha'))
    simp only [rise_one]
    linarith
  | succ d hd ih =>
    have hpos : 1 ≤ (E.card:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr (h.nonempty hv ha'))
    obtain ⟨z, hz, he⟩ := exists_rise hd hpos
    have hbound : (A.card:ℝ) ≤ cap d z := by
      apply layer_estimate hd hv _ h hz he
      intro L B u hb hu hL
      apply ih hb (hv.comp _ (Fin.succ_injective d)) hu hL
      exact card_pos.mp (by exact_mod_cast (rise_pos d (by linarith : 0 < u)).trans_le hL)
    rw [rise_diff, ← he]
    apply rise_le d (by linarith)
    by_contra! hh
    have hh' := cap_lt d hz hh
    rw [cap_succ] at hh'
    exact hh'.not_ge (ha.trans hbound)

/-- As a single arithmetic inequality, with the exact leading constant. -/
theorem Covers.power (h : Covers A E v) (hd : 0 < d) (hv : LinearIndependent ℚ v)
    (ha : A.Nonempty) : d^d * A.card^(d-1) ≤ d.factorial * E.card^d := by
  obtain ⟨u, hu, hA⟩ := exists_rise hd (show 1 ≤ (A.card:ℝ) by
    exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ha))
  have hb := h.binomial hd hv hu hA.le
  have hu' : 0 < u := by linarith
  have hh : (d:ℝ)*A.card ≤ u*E.card := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hu'.le)
    rw [mul_sub, rise_next, hA]
    exact le_of_eq (by ring)
  have hup := pow_le_rise d hu'
  rw [hA] at hup
  have hac : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  suffices (d:ℝ)^d * (A.card:ℝ)^(d-1) ≤ d.factorial * (E.card:ℝ)^d by exact_mod_cast this
  apply le_of_mul_le_mul_right _ hac
  calc
    _ = ((d:ℝ) * A.card)^d := by
      rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
    _ ≤ (u*E.card)^d := pow_le_pow_left₀ (by positivity) hh d
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hup (by positivity : 0 ≤ (E.card:ℝ)^d)).trans
        (le_of_eq (by ring))

section Sumset
variable [DecidableEq V]

omit [Module ℚ V] in
private theorem boundary (A : Finset V) (v : Fin d → V) :
    ∃ E, Covers A E v ∧ E.card = (A + insert 0 (univ.image v)).card - A.card := by
  let D := insert 0 (univ.image v)
  have ha : A ⊆ A + D := by
    intro a h
    exact mem_add.mpr ⟨a, h, 0, mem_insert_self _ _, add_zero _⟩
  refine ⟨(A+D) \ A, ?_, card_sdiff_of_subset ha⟩
  intro a h i
  by_cases he : a + v i ∈ A
  · exact Or.inl he
  · exact Or.inr (mem_sdiff.mpr ⟨mem_add.mpr ⟨a, h, v i, mem_insert_of_mem
      (mem_image_of_mem v (mem_univ i)), rfl⟩, he⟩)

theorem binomial (hd : 0 < d) (hv : LinearIndependent ℚ v) (hx : 1 ≤ x)
    (ha : rise d x ≤ (A.card:ℝ)) :
    rise d (x+1) - rise d x ≤ (((A + insert 0 (univ.image v)).card - A.card : ℕ):ℝ) := by
  obtain ⟨E, h, he⟩ := boundary A v
  rw [← he]
  exact h.binomial hd hv hx ha

theorem power (hd : 0 < d) (hv : LinearIndependent ℚ v) (ha : A.Nonempty) :
    d^d * A.card^(d-1) ≤ d.factorial * ((A + insert 0 (univ.image v)).card - A.card)^d := by
  obtain ⟨E, h, he⟩ := boundary A v
  rw [← he]
  exact h.power hd hv ha

end Sumset

end Simplex

end ComplexGap


end Directions.Critical
