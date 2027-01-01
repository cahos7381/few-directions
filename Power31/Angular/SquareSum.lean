/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareStep

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Summing all dyadic scales with a bounded collar error
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ}


theorem prefix_bound (h : s ≤ d) (hf : ∀ t, 0 ≤ f t) :
    ∑ t ∈ range s, f t ≤ ∑ t ∈ range d, f t :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun t _ _ => hf t)

theorem shifted (h : r = 0 ∨ s+r ≤ d) (hf : ∀ t, 0 ≤ f t) :
    ∑ t ∈ range r, f (s+t) ≤ ∑ t ∈ range d, f t := by
  rcases h with rfl|h
  · simp only [range_zero,sum_empty]
    exact sum_nonneg fun _ _ => hf _
  have h' := prefix_bound h hf
  rw [sum_range_add] at h'
  exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => hf _)).trans h'

theorem crude {A : ℝ} (h : ∀ t, f t ≤ A) (d : ℕ) :
    ∑ t ∈ range d, f t ≤ d*A := by
  refine (sum_le_sum fun t _ => h t).trans ?_
  simp

theorem ends {A : ℝ} (hf : ∀ t, 0 ≤ f t) (hh : ∀ t, f t ≤ A)
    (h : d ≤ k+r+l) :
    ∑ t ∈ range d, f t ≤ ∑ t ∈ range r, f (k+t) + ((k:ℝ)+l)*A := by
  have ht := prefix_bound h hf
  rw [sum_range_add,sum_range_add] at ht
  linarith only [ht,crude hh k,crude (f:=fun t => f (k+r+t)) (fun _ => hh _) l]

theorem collar_sum {A : ℝ} (hf : ∀ t, 0 ≤ f t) (hh : ∀ t, f t ≤ A) (s r : ℕ) :
    ∑ t ∈ range r, (f (s+t)-f t) ≤ s*A := by
  have ht := sum_range_add f s r
  rw [add_comm s r,sum_range_add] at ht
  rw [sum_sub_distrib]
  linarith only [ht,crude (f:=fun t => f (r+t)) (fun _ => hh _) s,
    sum_nonneg (s:=range s) (fun t _ => hf t)]

theorem trim_le (M u : ℕ) : trim M u ≤ u := by
  unfold trim
  split <;> simp

theorem sum_widths (b k r : ℕ) :
    ∑ t ∈ range r, ((2^(k+t)*b:ℕ):ℝ) ≤ (2^(k+r)*b:ℕ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,←add_assoc,pow_succ]
    push_cast at ih ⊢
    linarith

theorem sum_trim (M b k r : ℕ) :
    ∑ t ∈ range r, trim M (2^(k+t)*b) ≤ 2*M := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    by_cases he : 2^(k+r)*b ≤ M
    · have hh := (sum_le_sum (s:=range r) (fun t _ => trim_le M (2^(k+t)*b))).trans
        (sum_widths b k r)
      have hh' : ((2^(k+r)*b:ℕ):ℝ) ≤ M := by exact_mod_cast he
      rw [trim,ite_eq_left he]
      linarith only [hh,hh']
    rw [trim,ite_eq_right he,add_zero]
    exact ih

def reserve (l k B : ℕ) : ℝ :=
  (k:ℝ)+l + 9/1000*(3+k) + 4*((B:ℝ)+1)*(2:ℝ)^l

theorem reserve_nonneg (l k B : ℕ) : 0 ≤ reserve l k B := by unfold reserve;positivity

theorem total_budget (hf : Monotone f) (hp : ∀ i v, 0 ≤ p i v)
    (h : Improves M b l k B G f p) (hB : 4 ≤ B) (hb : 0 < b) (d : ℕ) :
    (∑ t ∈ range d, total M G f (2^t*b)) ≤
      2*(reserve l k B+1)*((M:ℝ)+∑ t ∈ range d, fee M b p t) := by
  let r := d-k-l
  let F := fun t : ℕ => total M G f (2^t*b)
  let H := fun t : ℕ => haloSum M G (2^t*b)
  have hf₀ : ∀ t, 0 ≤ F t := fun _ => total_nonneg ..
  have hf₁ : ∀ t, F t ≤ M := fun _ => total_le hf _ _ _
  have hh₀ : ∀ t, 0 ≤ H t := fun _ => haloSum_nonneg ..
  have hh₁ : ∀ t, H t ≤ M := fun _ => haloSum_le ..
  have hr : r = 0 ∨ l+k+r ≤ d := by unfold r;omega
  have h₁ := ends hf₀ hf₁ (show d ≤ k+r+l by unfold r;omega)
  have h₂ := prefix_bound (show r ≤ d by unfold r;omega) hf₀
  have h₃ := shifted hr hf₀
  have h₄ := collar_sum hh₀ hh₁ (3+k) r
  have h₅ := shifted hr (fee_nonneg hp M b)
  have h₆ := mul_le_mul_of_nonneg_left (sum_trim M b k r)
    (by positivity : 0 ≤ 2*((B:ℝ)+1)*(2:ℝ)^l)
  have he := sum_le_sum (s:=range r) (fun t _ => level_rec hf hp h hB hb t)
  simp only [sum_add_distrib,←mul_sum] at he
  have hbound : (∑ t ∈ range d, F t) ≤
      (19/1000)*(∑ t ∈ range d, F t) + reserve l k B*M + ∑ t ∈ range d, fee M b p t := by
    unfold reserve
    push_cast at h₄
    dsimp only [F,H] at h₁ h₂ h₃ h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,he]
  have h₇ := sum_nonneg (s:=range d) (fun t _ => hf₀ t)
  have h₈ := sum_nonneg (s:=range d) (fun t _ => fee_nonneg hp M b t)
  change (∑ t ∈ range d, F t) ≤ _
  linarith only [hbound,h₇,h₈,Nat.cast_nonneg (α:=ℝ) M,mul_nonneg (reserve_nonneg l k B) h₈]

end Directions.BandGap.Lift.Polar
