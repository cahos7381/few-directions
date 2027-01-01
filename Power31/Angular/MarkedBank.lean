/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.EntropyCharge

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {M a n k b d N l : ℕ} {t : ℕ → ℕ} {w : ℕ → ℝ} {α : Type*}
  {Z : Finset α} {z : ℕ → α} {V U : ℕ → ℕ → ℝ}

theorem finite_sq_bound (s : Finset α) {x u v : α → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (h : ∀ i ∈ s, x i ^ 2 ≤ u i * v i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, u i) * ∑ i ∈ s, v i := by
  have hh : ∑ i ∈ s, x i ≤ ∑ i ∈ s, √(u i)*√(v i) := by
    apply sum_le_sum
    intro i hi
    rw [←Real.sqrt_mul (hu i hi)]
    exact Real.le_sqrt_of_sq_le (h i hi)
  refine (pow_le_pow_left₀ (sum_nonneg hx) hh 2).trans ?_
  have hh' := sum_mul_sq_le_sq_mul_sq s (fun i => √(u i)) (fun i => √(v i))
  rw [sum_congr rfl (fun i hi => Real.sq_sqrt (hu i hi)),
    sum_congr rfl (fun i hi => Real.sq_sqrt (hv i hi))] at hh'
  exact hh'

theorem deck_mono (hk : 0 < k) (_hb : 0 < b)
    (h : ∀ a n, b ≤ n → a+n ≤ M → V a n ≤ U a n) :
    deck M k b V ≤ deck M k b U :=
  sum_le_sum fun _ hi => h _ _ (Nat.le_mul_of_pos_left _ hk) (slots_valid hi)

theorem bank_mono (hk : 0 < k) (hb : 0 < b)
    (h : ∀ a n, b ≤ n → a+n ≤ M → V a n ≤ U a n) :
    bank M k b d V ≤ bank M k b d U := by
  apply sum_le_sum
  intro i _
  exact deck_mono hk (by positivity) (fun a n hn => h a n
    (le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i)) hn))

theorem deck_comm (M k b : ℕ) (Z : Finset α) (V : α → ℕ → ℕ → ℝ) :
    deck M k b (fun a n => ∑ x ∈ Z, V x a n) = ∑ x ∈ Z, deck M k b (V x) :=
  sum_comm

theorem bank_comm (M k b d : ℕ) (Z : Finset α) (V : α → ℕ → ℕ → ℝ) :
    bank M k b d (fun a n => ∑ x ∈ Z, V x a n) = ∑ x ∈ Z, bank M k b d (V x) := by
  simp only [bank,deck_comm]
  exact sum_comm

theorem bank_add (M k b d : ℕ) (U V : ℕ → ℕ → ℝ) :
    bank M k b d (fun a n => U a n + V a n) = bank M k b d U + bank M k b d V := by
  simp only [bank,deck,sum_add_distrib]

theorem bank_mul (M k b d : ℕ) (c : ℝ) (V : ℕ → ℕ → ℝ) :
    bank M k b d (fun a n => c*V a n) = c*bank M k b d V := by
  simp only [bank,deck,mul_sum]

/-- Mean absolute conditional CDF discrepancy. -/
def err (Z : Finset α) (z : ℕ → α) (a n : ℕ) :=
  (∑ x ∈ Z, error (face z x) a n) / n

def energy (V : ℕ → ℕ → ℝ) (a n : ℕ) := n * (V a n)^2

theorem err_nonneg (Z : Finset α) (z : ℕ → α) (a n : ℕ) :
    0 ≤ err Z z a n :=
  div_nonneg (sum_nonneg fun _ _ => error_nonneg ..) (Nat.cast_nonneg _)

theorem error_square (P : ℕ → Prop) (a n : ℕ) :
    (error P a n)^2 = hits P a n * sqError P a n := by
  rcases (hits_nonneg P a n).eq_or_lt with hh|hh
  · have he := le_antisymm ((error_upper P a n).trans hh.ge) (error_nonneg ..)
    rw [←hh,he]
    simp
  rw [sqError,mul_div_cancel₀ _ hh.ne']

theorem Marks.energy_le (hz : Marks M Z z) (hv : a+n ≤ M) (hn : 0 < n) :
    energy (err Z z) a n ≤ ∑ x ∈ Z, sqError (face z x) a n := by
  have hh := finite_sq_bound Z (fun x _ => error_nonneg (face z x) a n)
    (fun x _ => hits_nonneg (face z x) a n) (fun x _ => sqError_nonneg (face z x) a n)
    (fun _ _ => (error_square ..).le)
  rw [hz.total hv] at hh
  rw [Polar.energy,err,div_pow]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hh hp.le]

theorem Marks.bank_cost (hz : Marks M Z z) (hd : 0 < M) (hk : Odd k) (hb : 0 < b)
    (d : ℕ) :
    bank M k b d (energy (err Z z)) ≤ 4*(deck M k b (fun _ n => (n:ℝ)) +
        192*deck M k b (potential Z z)) := by
  have hp := hz.pos hd
  have hk' : 0 < k := by have := Nat.odd_iff.mp hk; omega
  have he : deck M k b (fun _ n => (n:ℝ)) =
      ∑ x ∈ Z, deck M k b (hits (face z x)) := by
    rw [←deck_comm M k b Z (fun x => hits (face z x))]
    exact sum_congr rfl fun _ hi => (hz.total (slots_valid hi)).symm
  refine le_trans (bank_mono (U:=fun a n => ∑ x ∈ Z, sqError (face z x) a n) hk' hb
    (fun _ _ hn hv => hz.energy_le hv (hb.trans_le hn))) ?_
  unfold potential
  rw [bank_comm M k b d Z (fun x => sqError (face z x)),he,
    deck_comm M k b Z (fun x => cost (face z x) (1/Z.card)),mul_sum,←sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => bank_le M d hk hb _ (by positivity)

theorem Marks.bank_charge (hz : Marks M Z z) (hd : 0 < M) (hk : Odd k) (hb : 0 < b)
    (h : Dominates M t w z) (ht : Monotone t) (hw : Z.card ≤ N*2^l)
    (hN : N ≤ b) (d : ℕ) :
    bank M k b d (energy (err Z z)) ≤ 772 * (l+1:ℝ) *
        (k * ∑ i ∈ range M, toll N t w i) := by
  have hh : ∀ {i}, i ∈ range M → 1 ≤ toll N t w i := fun hi => h.toll_one N hi
  let V := fun (a n : ℕ) => ∑ i ∈ bar a n, toll N t w i
  have hl : ∀ a n, a+n ≤ M → (n:ℝ) ≤ V a n := by
    intro a n hv
    simpa using sum_le_sum (s:=bar a n) (f:=fun _ => (1:ℝ)) (g:=toll N t w)
      (fun _ hi => hh (bar_sub hv hi))
  have hk' : 0 < k := by have := Nat.odd_iff.mp hk; omega
  have h₁ : deck M k b (fun _ n => (n:ℝ)) ≤ deck M k b V :=
    deck_mono hk' hb fun _ _ _ hv => hl _ _ hv
  have h₂ : deck M k b (potential Z z) ≤ (l+1:ℝ) * deck M k b V := by
    unfold deck
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hv := slots_valid hi
    have hn := Nat.le_mul_of_pos_left b hk'
    have hu := hz.charge h ht hw hv (hb.trans_le hn) (hN.trans hn)
    have hs := mul_le_mul_of_nonneg_right (hl _ _ hv) (Nat.cast_nonneg l : (0:ℝ) ≤ l)
    change potential Z z (i*b) (k*b) ≤ V _ _ + _ at hu
    linarith only [hu,hs]
  have h₃ : deck M k b V ≤ k * ∑ i ∈ range M, toll N t w i :=
    deck_sum M k hb _ (fun _ hi => zero_le_one.trans (hh hi))
  have h₄ : 0 ≤ deck M k b V :=
    deck_nonneg (fun a n _ hv => (Nat.cast_nonneg n).trans (hl a n hv)) hk' hb
  linarith only [hz.bank_cost hd hk hb d,h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₃
    (Nat.cast_nonneg l : (0:ℝ) ≤ l), mul_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l) h₄]

end Directions.BandGap.Lift.Polar
