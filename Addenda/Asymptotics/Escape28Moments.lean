module

public import Addenda.Asymptotics.Escape28Polynomial
public import Directions.Reduction.Trace27Countable
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Elementary moment identities on a chord of the quadratic disk law
-/

@[expose] public section
noncomputable section

open Set MeasureTheory intervalIntegral

namespace Directions.BandGap.Escape28.Radial

variable {W a b r z l p : ℝ}

theorem dens_nonneg (h : W ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 ≤ density W x := by
  unfold density
  linarith only [h.2,mul_nonneg h.1 (sq_nonneg (1-x))]

theorem dH (W x : ℝ) : HasDerivAt (H W) (density W x) x := by
  have h := hasDerivAt_id' x
  convert! (h.sub ((h.pow 2).const_mul W)).add (((h.pow 3).const_mul W).div_const 3) using 1
  unfold density
  norm_num
  ring

theorem dA (W x : ℝ) : HasDerivAt (A W) ((1-x)*density W x) x := by
  have h := hasDerivAt_id' x
  convert! ((h.sub (((h.pow 2).const_mul (1+2*W)).div_const 2)).add
    ((h.pow 3).const_mul W)).sub (((h.pow 4).const_mul W).div_const 4) using 1
  unfold density
  norm_num
  ring

theorem dM (W x : ℝ) : HasDerivAt (M W) (H W x*(1-x)*density W x) x := by
  have h := hasDerivAt_id' x
  convert! ((((((h.pow 2).div_const 2).sub (((h.pow 3).const_mul (1+3*W)).div_const 3)).add
    (((h.pow 4).const_mul (13*W+6*W^2)).div_const 12)).sub
    (((h.pow 5).const_mul (4*W+11*W^2)).div_const 15)).add
    (((h.pow 6).const_mul (W^2)).div_const 3)).sub
    (((h.pow 7).const_mul (W^2)).div_const 21) using 1
  unfold density H
  norm_num
  ring

theorem H_zero (W : ℝ) : H W 0 = 0 := by simp [H]

theorem H_symm (W x : ℝ) : H W (2-x) = 2*H W 1-H W x := by unfold H; ring

theorem A_symm (W x : ℝ) : A W (2-x) = A W x := by unfold A; ring

theorem H_mono (h : W ∈ Icc (0:ℝ) 1) : StrictMono (H W) := by
  intro x y hxy
  have he : H W y - H W x =
      (y-x)*(1-W+W*((x+y)/2-1)^2 + W*(y-x)^2/12) := by
    unfold H
    ring
  rw [← sub_pos,he]
  refine mul_pos (sub_pos.mpr hxy) ?_
  rcases h.1.eq_or_lt with h₀|h₀
  · simp [← h₀]
  have hu := sub_pos.mpr hxy
  exact add_pos_of_nonneg_of_pos (add_nonneg (sub_nonneg.mpr h.2)
    (mul_nonneg h₀.le (sq_nonneg _))) (by positivity)

theorem depth (ha : 0 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ H W a) :
    ∃ r ∈ Icc (0:ℝ) a, H W r = p := by
  have hh : Continuous (H W) := continuous_iff_continuousAt.mpr fun x => (dH W x).continuousAt
  exact intermediate_value_Icc ha hh.continuousOn (show p ∈ Icc (H W 0) (H W a) from
    ⟨by rwa [H_zero],hp'⟩)

def J (W p l : ℝ) := p^2*l/3 - p*W*l^4/18 + W*(1-W)*l^5/15 + W^2*l^7/189

theorem dJ (W p x : ℝ) : HasDerivAt (J W p)
    ((3*p-W*x^3)^2/27 + W*(1-W)*x^4/3) x := by
  have h := hasDerivAt_id' x
  convert! ((((h.const_mul (p^2)).div_const 3).sub (((h.pow 4).const_mul (p*W)).div_const 18)).add
    (((h.pow 5).const_mul (W*(1-W))).div_const 15)).add
    (((h.pow 7).const_mul (W^2)).div_const 189) using 1
  norm_num
  ring

theorem J_mono (h : W ∈ Icc (0:ℝ) 1) (p : ℝ) : Monotone (J W p) := by
  apply monotone_of_hasDerivAt_nonneg (dJ W p)
  intro x
  exact add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2)) (by positivity)) (by norm_num))

def endpoint (W r : ℝ) := 2*H W r*A W r-4*M W r

def price (W r : ℝ) := 2*(A W r-(1-r)*H W r)

theorem endpoint_eq (W r : ℝ) : endpoint W r = J W (H W r) r := by
  unfold endpoint J H A M
  ring

theorem dE (W x : ℝ) : HasDerivAt (endpoint W) (price W x*density W x) x := by
  convert! (((dH W x).const_mul 2).mul (dA W x)).sub ((dM W x).const_mul 4) using 1
  unfold price
  ring

theorem dP (W x : ℝ) : HasDerivAt (price W) (2*H W x) x := by
  have hh := ((hasDerivAt_id' x).const_sub 1).mul (dH W x)
  convert! ((dA W x).sub hh).const_mul 2 using 1
  ring

theorem price_mono (h : W ∈ Icc (0:ℝ) 1) : MonotoneOn (price W) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (show Continuous (price W) from continuous_iff_continuousAt.mpr fun x => (dP W x).continuousAt).continuousOn
    (fun x _ => (dP W x).hasDerivWithinAt) ?_
  intro x hx
  apply mul_nonneg (by norm_num)
  simpa only [H_zero] using (H_mono h).monotone (show 0 ≤ x from interior_subset hx)

theorem tangent (h : W ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (hl : 0 ≤ l) :
    endpoint W r + price W r*(H W l-H W r) ≤ endpoint W l := by
  let f := fun x => endpoint W x - price W r*H W x
  have hd (x) : HasDerivAt f ((price W x-price W r)*density W x) x := by
    convert! (dE W x).sub ((dH W x).const_mul (price W r)) using 1
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hh : f r ≤ f l := by
    rcases le_total r l with h₁|h₁
    · have hm : MonotoneOn f (Ici r) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hc.continuousOn
          (fun x _ => (hd x).hasDerivWithinAt) ?_
        intro x hx
        have h₂ : r ≤ x := interior_subset hx
        exact mul_nonneg (sub_nonneg.mpr (price_mono h hr (hr.trans h₂) h₂)) (dens_nonneg h _)
      exact hm le_rfl h₁ h₁
    have hm : AntitoneOn f (Icc 0 r) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
        (fun x _ => (hd x).hasDerivWithinAt) ?_
      intro x hx
      have h₂ : x ∈ Icc 0 r := interior_subset hx
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (price_mono h h₂.1 hr h₂.2))
        (dens_nonneg h _)
    exact hm ⟨hl,h₁⟩ ⟨hr,le_rfl⟩ h₁
  unfold f at hh
  linarith

theorem compressed (h : W ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) (hr : 0 ≤ r) :
    endpoint W r + price W r*((H W b-H W a)-H W r) ≤ J W (H W b-H W a) (b-a) := by
  have hu : H W b-H W a ≤ H W (b-a) := by
    have hh := mul_nonneg (mul_nonneg (mul_nonneg h.1 ha) (sub_nonneg.mpr hab))
      (sub_nonneg.mpr hb)
    unfold H
    linarith only [hh]
  obtain ⟨l,hl,he⟩ := depth (sub_nonneg.mpr hab) (sub_nonneg.mpr ((H_mono h).monotone hab)) hu
  rw [← he]
  have ht := tangent h hr hl.1
  rw [endpoint_eq W l] at ht
  exact ht.trans (J_mono h _ hl.2)

end Directions.BandGap.Escape28.Radial
