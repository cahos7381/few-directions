/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareIndex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Charging an ordinary level to a coarser and a finer level
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ}


theorem rim_or_valid (hv : 0 < v) (B x M : ℕ) :
    border M ((B+1)*v) x = 1 ∨ B ≤ x/v ∧ (x/v+B+1)*v ≤ M := by
  by_cases h : x < (B+1)*v ∨ M ≤ x + (B+1)*v
  · exact Or.inl (by rw [border,ite_eq_left h])
  have hb := cell_bounds x hv
  right
  simp only [add_mul,one_mul] at h hb ⊢
  exact ⟨Nat.le_of_mul_le_mul_right (by omega : B*v ≤ (x/v)*v) hv,by omega⟩

theorem reduce_factor {F y : ℝ} (hw : 0 < w) (he : u = 2^k*w) (hy : w*y ≤ F) :
    1 / (1000 * (2^k:ℝ)) * y ≤ 1 / (1000 * (u:ℝ)) * F := by
  have h₁ : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc]
  calc
    _ = 1 / (1000 * (2:ℝ)^k * w) * ((w:ℝ)*y) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

theorem point_rec (hf : Monotone f) (hp : ∀ i v, 0 ≤ p i v)
    (h : Improves M b l k B G f p) (hB : 4 ≤ B)
    (hw : 0 < w) (hb : b ≤ w) (hu : u = 2^k*w) (hv : v = 2^l*u) (x : ℕ) :
    paint M G f u x ≤
      (1/100:ℝ) * paint M G f v x + pointFee M v p x +
      1 / (1000 * (u:ℝ)) * forward M u (further M G f w u) x +
      border M ((B+1)*v) x := by
  let i := x/v
  let j := x/u
  have hu' : 0 < u := by rw [hu];positivity
  have hv' : 0 < v := by rw [hv];positivity
  have hwu : w ≤ u := by rw [hu];exact Nat.le_mul_of_pos_left _ (by positivity)
  have h₀ := border_nonneg M ((B+1)*v) x
  have h₁ := mul_nonneg (by norm_num : (0:ℝ) ≤ 1/100) (paint_nonneg M G f v x)
  have h₂ := pointFee_nonneg hp M v x
  have h₃ := mul_nonneg (by positivity : 0 ≤ 1/(1000*(u:ℝ)))
    (forward_nonneg (further_nonneg hwu M G f) M u x)
  rcases rim_or_valid hv' B x M with he|⟨hi,hvM⟩
  · rw [he]
    exact (paint_le hf M G u x).trans
      (le_add_of_nonneg_left (add_nonneg (add_nonneg h₁ h₂) h₃))
  have hinside : inside M v i :=
    ⟨hB.trans hi,(Nat.mul_le_mul_right v (by unfold i;omega : i+5 ≤ x/v+B+1)).trans hvM⟩
  by_cases ha : (j+1)*u ≤ M ∧ Near G u j
  · have hj := parent_index hu' hv' hv x
    have hg := parent_near hu' hv' hv hj ha.2
    have hyp := h w i
    dsimp only at hyp
    rw [←hu,←hv] at hyp
    obtain ⟨z,hz,hprice⟩ := hyp hb hi hvM (meets_nine hinside.1 hg) j hj
    have hvalid := child_inside hu' hv' hv hj hinside
    have hcost := reduce_factor hw hu (child_cost hf hw hu' hwu hu hvalid ha.2 hz (x:=x) rfl)
    have hfull : (i+1)*v ≤ M :=
      (Nat.mul_le_mul_right v (by omega : i+1 ≤ i+5)).trans hinside.2
    rw [paint,ite_eq_left ha,paint,ite_eq_left ⟨hfull,hg⟩,pointFee,ite_eq_left hfull]
    dsimp only [i,j] at hprice hcost
    linarith only [hprice,hcost,h₀]
  rw [paint,ite_eq_right ha]
  exact add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₀

theorem normalized_forward (hg : ∀ y, 0 ≤ g y) (M : ℕ) (hu : 0 < u) :
    1/(1000*(u:ℝ)) * (∑ x ∈ range M, forward M u g x) ≤
      9/1000 * ∑ x ∈ range M, g x := by
  have hu' : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  calc
    _ ≤ 1/(1000*(u:ℝ)) * (9*u*∑ x ∈ range M, g x) :=
      mul_le_mul_of_nonneg_left (forward_sum hg M hu) (by positivity)
    _ = _ := by field_simp

def trim (M u : ℕ) : ℝ := if u ≤ M then (u:ℝ) else 0

theorem level_rec (hf : Monotone f) (hp : ∀ i v, 0 ≤ p i v)
    (h : Improves M b l k B G f p) (hB : 4 ≤ B) (hb : 0 < b) (r : ℕ) :
    let w := 2^r*b
    let u := 2^(k+r)*b
    let v := 2^(l+k+r)*b
    total M G f u ≤ (1/100:ℝ)*total M G f v + fee M b p (l+k+r) +
      9/1000*(total M G f w + (haloSum M G (2^(3+k+r)*b)-haloSum M G w)) +
      2*((B:ℝ)+1)*(2:ℝ)^l*trim M u := by
  intro w u v
  have hw : 0 < w := by unfold w; positivity
  have hu : u = 2^k*w := by unfold w u; rw [pow_add,mul_assoc]
  have hv : v = 2^l*u := by unfold v u; rw [add_assoc,pow_add,mul_assoc]
  have hu' : 0 < u := by rw [hu];positivity
  have hb' : b ≤ w := Nat.le_mul_of_pos_left _ (by positivity)
  have hwu : w ≤ u := by rw [hu];exact Nat.le_mul_of_pos_left _ (by positivity)
  have he : 2^(3+k+r)*b = 8*u := by
    unfold u
    rw [add_assoc,pow_add,mul_assoc]
    norm_num
  rw [he]
  by_cases hm : u ≤ M
  · have he' := sum_le_sum (s:=range M) (fun x _ =>
      point_rec hf hp h hB hw hb' hu hv x)
    simp only [sum_add_distrib,←mul_sum] at he'
    have hbdr := border_sum M ((B+1)*v)
    have hbdr' : (2:ℝ)*((B+1)*v:ℕ) = 2*((B:ℝ)+1)*(2:ℝ)^l*trim M u := by
      rw [hv,trim,ite_eq_left hm]
      push_cast
      ring
    rw [hbdr'] at hbdr
    have hfwd := normalized_forward (further_nonneg hwu M G f) M hu'
    rw [further_sum] at hfwd
    exact he'.trans (add_le_add (add_le_add (add_le_add le_rfl
      (pointFee_sum hp M hb (l+k+r))) hfwd) hbdr)
  rw [total_zero (by omega : M < u),trim,ite_eq_right hm,mul_zero,add_zero]
  have h₁ := sum_nonneg (s:=range M) (fun x _ => further_nonneg hwu M G f x)
  rw [further_sum] at h₁
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (total_nonneg ..))
    (fee_nonneg hp _ _ _)) (mul_nonneg (by norm_num) h₁)

end Directions.BandGap.Lift.Polar
