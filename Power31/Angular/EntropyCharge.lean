/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.TieEntropy

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {M a n N l : ℕ} {t : ℕ → ℕ} {w : ℕ → ℝ} {α : Type*}
  {Z : Finset α} {z : ℕ → α}

def Marks (M : ℕ) (Z : Finset α) (z : ℕ → α) : Prop :=
  ∀ i ∈ range M, z i ∈ Z

def potential (Z : Finset α) (z : ℕ → α) (a n : ℕ) :=
  ∑ x ∈ Z, cost (face z x) (1/Z.card) a n

theorem filter_face (F : Finset ℕ) (z : ℕ → α) (x : α) :
    F.filter (face z x) = F.filter (fun i => z i = x) := by
  ext u
  simp [face]

theorem Marks.in_cell (hz : Marks M Z z) (hv : a+n ≤ M) :
    ∀ i ∈ bar a n, z i ∈ Z :=
  fun _ hi => hz _ (bar_sub hv hi)

theorem Marks.total (hz : Marks M Z z) (hv : a+n ≤ M) :
    ∑ x ∈ Z, hits (face z x) a n = (n : ℝ) := by
  simpa [hits,filter_face] using sum_fiberwise_of_maps_to (hz.in_cell hv) (fun _ => (1:ℝ))

theorem Marks.pos (hz : Marks M Z z) (hM : 0 < M) : (0:ℝ) < Z.card := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,hz 0 (mem_range.mpr hM)⟩)

theorem Marks.potential_nonneg (hz : Marks M Z z) (hv : a+n ≤ M) (hn : 0 < n) :
    0 ≤ potential Z z a n := by
  have hp := hz.pos (by omega)
  exact sum_nonneg fun _ _ => cost_nonneg _ (by positivity) a hn

theorem Marks.potential_bound (hz : Marks M Z z) (h : Dominates M t w z) (ht : Monotone t)
    (hv : a+n ≤ M) (hn : 0 < n) :
    potential Z z a n ≤ (∑ i ∈ bar a n, Real.log (w i)) +
      n * Real.log (span t a n * (Z.card : ℝ) / n) := by
  have hp := hz.pos (by omega)
  have hp' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hd : (0:ℝ) < span t a n := Nat.cast_pos.mpr (span_pos ..)
  let L := Real.log (span t a n * (Z.card : ℝ) / n)
  let y := (n:ℝ) * (1/Z.card)
  have hy : 0 < y := by unfold y; positivity
  have he : Real.log ((span t a n : ℝ) / y) = L := by
    unfold L y
    congr 1
    field_simp
  calc
    _ ≤ ∑ x ∈ Z, ((∑ i ∈ (bar a n).filter (fun i => z i = x), Real.log (w i)) +
        hits (face z x) a n * L - hits (face z x) a n + y) := by
      apply sum_le_sum
      intro x _
      unfold cost
      rw [loss_scaled (hits_nonneg ..) hy hd,he]
      unfold loss
      linarith only [h.cell ht hv x]
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,
        sum_fiberwise_of_maps_to (hz.in_cell hv),←sum_mul,hz.total hv,sum_const,nsmul_eq_mul]
      have he' : Z.card*y=(n:ℝ) := by unfold y; field_simp
      rw [he']
      unfold L
      ring

/-- One charge per rank controls gaps in the ambient list of labels,
conditional density, and the terminal costs of all marked forests. -/
def toll (N : ℕ) (t : ℕ → ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  Real.log (w i) + N * (gap t i : ℝ) + 1

theorem Dominates.toll_one (h : Dominates M t w z) (N : ℕ) {i : ℕ} (hi : i ∈ range M) :
    1 ≤ toll N t w i := by
  have hu := Real.log_nonneg (h.one hi)
  unfold toll
  exact le_add_of_nonneg_left (by positivity)

theorem toll_eq (N : ℕ) (t : ℕ → ℕ) (w : ℕ → ℝ) (a n : ℕ) :
    ∑ i ∈ bar a n, toll N t w i =
      (∑ i ∈ bar a n, Real.log (w i)) + N * (∑ i ∈ bar a n, (gap t i : ℝ)) + n := by
  simp only [toll,sum_add_distrib,←mul_sum,sum_const,bar_size,nsmul_eq_mul,mul_one]

theorem Marks.charge (hz : Marks M Z z) (h : Dominates M t w z) (ht : Monotone t)
    (hw : Z.card ≤ N*2^l) (hv : a+n ≤ M) (hn : 0 < n) (hN : N ≤ n) :
    potential Z z a n ≤ (∑ i ∈ bar a n, toll N t w i) + n * (l:ℝ) := by
  have hp := hz.pos (by omega)
  have hp' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hd : (0:ℝ) < span t a n := Nat.cast_pos.mpr (span_pos ..)
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right
    ((card_pos.mpr (show Z.Nonempty from ⟨z a,hz _ (mem_range.mpr (by omega))⟩)).trans_le hw))
  have hu : Real.log (span t a n * (Z.card : ℝ) / n) ≤
      (span t a n : ℝ) * N/n + l := by
    calc
      _ ≤ Real.log ((span t a n : ℝ)*N/n*2^l) := by
        apply Real.log_le_log (by positivity)
        rw [div_mul_eq_mul_div,mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hw) hd.le) hp'.le
      _ ≤ _ := by
        rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
        have hl : Real.log 2 ≤ 1 := by
          linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith only [Real.log_le_sub_one_of_pos (show 0 < (span t a n : ℝ)*N/n by positivity),
          mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have hu' := mul_le_mul_of_nonneg_left hu hp'.le
  rw [mul_add,mul_div_cancel₀ _ hp'.ne'] at hu'
  rw [toll_eq]
  linarith only [hu',hz.potential_bound h ht hv hn,
    mul_le_mul_of_nonneg_left (span_le_gap ht a n) hN'.le,(Nat.cast_le (α:=ℝ)).mpr hN]

end Directions.BandGap.Lift.Polar
