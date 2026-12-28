module

public import Directions.Reduction.Trace27Teams

/-!
# Normalizing local counts and passing to the upper limit
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter
open scoped Topology

variable {A B U E n : ℕ → ℕ} {a b t e : ℝ} {q L : ℕ} {d : ℝ}

def fraction (x n : ℕ) := (x:ℝ) / n

def fractionSq (x n : ℕ) := (x:ℝ) / (n:ℝ)^2

def Upper (u : ℕ → ℝ) (c : ℝ) := ∀ d : ℝ, c < d → ∀ᶠ i in atTop, u i < d

theorem Upper.compare {u v : ℕ → ℝ} {a b : ℝ} (hu : Upper u a)
    (hv : Tendsto v atTop (𝓝 b)) (h : a < b) : ∀ᶠ i in atTop, u i < v i := by
  obtain ⟨x,hx,hy⟩ := exists_between h
  filter_upwards [hu x hx,hv.eventually_const_lt hy] with i hi hi'
  exact hi.trans hi'

theorem normalized {A B W E n : ℕ} (hn : 0 < n) (hw : W ≤ n) (hq : 0 < q)
    (h : q*(A*B) < W^2 + q*L*(E+W)) :
    fraction A n * fraction B n ≤ (fraction W n)^2 / q +
      L * (fractionSq E n + (n:ℝ)⁻¹) := by
  have hi : (q:ℝ)*(A*B:ℕ) < (W:ℝ)^2 + q*L*(E+W:ℕ) := by exact_mod_cast h
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  push_cast at hi
  have ht : (W:ℝ) ≤ n := by exact_mod_cast hw
  unfold fraction fractionSq
  field_simp
  nlinarith only [hi,mul_le_mul_of_nonneg_left ht
    (show (0:ℝ) ≤ q*L by positivity)]

theorem fraction_order {x y n D : ℕ} (hn : 0 < n) :
    fraction x n ≤ (D:ℝ)*fraction y n ↔ x ≤ D*y := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [fraction,fraction,← mul_div_assoc,div_le_div_iff_of_pos_right hp]
  exact_mod_cast Iff.rfl

theorem threshold {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 t)) (ht : 0 < t) :
    ∃ h : ℕ, 0 < h ∧ ∀ᶠ i in atTop, 1 ≤ (h:ℝ)*v i := by
  obtain ⟨h,hh⟩ := exists_nat_gt t⁻¹
  have h₀ : (0:ℝ) < h := (inv_pos.mpr ht).trans hh
  have he : 1 < (h:ℝ)*t := by
    rwa [← inv_lt_iff_one_lt_mul₀ ht]
  exact ⟨h,by exact_mod_cast h₀,((hv.const_mul (h:ℝ)).eventually_const_lt he).mono
    (fun _ h' => h'.le)⟩

theorem normalized_limit (ha : Tendsto (fun i => fraction (A i) (n i)) atTop (𝓝 a))
    (hb : Tendsto (fun i => fraction (B i) (n i)) atTop (𝓝 b))
    (hu : Tendsto (fun i => fraction (U i) (n i)) atTop (𝓝 t))
    (he : Upper (fun i => fractionSq (E i) (n i)) e)
    (hn : Tendsto n atTop atTop) (hq : 0 < q)
    (h : ∀ᶠ i in atTop, U i ≤ n i ∧
      q*(A i*B i) < U i^2 + q*L*(E i+U i)) :
    a*b ≤ t^2 / q + L*e := by
  have hn' : Tendsto (fun i => (n i : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  have hh (d : ℝ) (hd : e < d) : a*b ≤ t^2 / q + L*d := by
    have hv := ((hu.pow 2).div_const (q:ℝ)).add ((hn'.const_add d).const_mul (L:ℝ))
    rw [add_zero] at hv
    apply le_of_tendsto_of_tendsto (ha.mul hb) hv
    filter_upwards [h,he d hd,hn.eventually (eventually_gt_atTop 0)] with i hi ht hp
    exact (normalized hp hi.1 hq hi.2).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add ht.le le_rfl) (Nat.cast_nonneg _)))
  have hv : Tendsto (fun d : ℝ => t^2/q + L*d) (𝓝[>] e) (𝓝 (t^2/q + L*e)) :=
    (show ContinuousAt (fun d : ℝ => t^2/q + L*d) e by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto hv (eventually_mem_nhdsWithin.mono fun d hd => hh d hd)

end SampleScreen

end Trace
end Directions
