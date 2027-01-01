/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelLimits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label
open Real
open scoped Topology
variable {d r C k e m M : ℕ} {x y z α β ρ a b p c D B t X ℓ : ℝ}

/-- The first-order enlargement cost of the outer box. -/
theorem swell_limits (hd : 0 < d) (hM : 0 < M) (ht : 0 < t) :
    Tendsto (fun k => swell d (blocks d t k) M) atTop (𝓝 1) ∧
    Tendsto (fun k => scale d k*(swell d (blocks d t k) M-1)) atTop (𝓝 (d/(t*M))) := by
  let z := fun k => 1 / ((blocks d t k:ℝ)*M)
  have hq := (blocks_limit hd ht).mul_const (M:ℝ)
  have hxz : Tendsto (fun k => scale d k * z k) atTop (𝓝 (1/(t*M))) := by
    refine (tendsto_const_nhds.div hq (by positivity)).congr' ?_
    filter_upwards [level_top.eventually_gt_atTop 0] with k hk
    have hx := scale_pos d hk
    have hm := blocks_pos ht hx
    change 1 / (((blocks d t k:ℝ) / scale d k)*M) = scale d k * (1 / ((blocks d t k:ℝ)*M))
    field_simp
  have hz : Tendsto z atTop (𝓝 0) := by
    refine (hxz.div_atTop (scale_top hd)).congr' ?_
    filter_upwards [level_top.eventually_gt_atTop 0] with k hk
    exact mul_div_cancel_left₀ _ (scale_pos d hk).ne'
  have hs (n : ℕ) : Tendsto (fun k => swell n (blocks d t k) M) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow, z, swell] using ((tendsto_const_nhds (x := (1:ℝ))).add hz).pow n
  refine ⟨hs d, ?_⟩
  suffices ∀ n : ℕ, Tendsto (fun k => scale d k*(swell n (blocks d t k) M-1))
      atTop (𝓝 (n/(t*M))) from this d
  intro n
  induction n with
  | zero => simp [swell]
  | succ n ih =>
    have hh := ih.add ((hs n).mul hxz)
    rw [one_mul, ← add_div, ← Nat.cast_succ] at hh
    refine hh.congr fun k => ?_
    unfold swell z
    ring

/-- A bad value of the loss, at the fixed simplex scale. -/
def Low (d r C : ℕ) (B : ℝ) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∃ e : ℕ, Estimate d r C k e ∧ scale d k * ((e:ℝ)/k) ≤ B

theorem Low.bound (hlow : Low d r C B)
    (hd : 0 < d) (hr : 0 < r) (ha : 0 < a) (hab : a < b) (hbp : b < p)
    (hp : p < (d:ℝ)⁻¹) (hc : 0 ≤ c) (hcd : c^d * (d.factorial:ℝ) ≤ (d:ℝ)^d)
    (hD : 0 < D) (hD' : (r:ℝ)*a*D^d = 1) (ht : 0 < t) (hM : 0 < M) :
    c*(((d:ℝ)+1)*(1-p*d/(p-b)*t*B)-1) ≤ D*d*(d/(t*M)+B) := by
  obtain ⟨hs, hs'⟩ := swell_limits hd hM ht
  have hpr := price_limit d M hab
  have hpr' := hpr.div_atTop (scale_top hd)
  have hm := miss_limit hd C ht hbp hp
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).sub ((hpr'.add hm).mul_const B))
  have hleft := (((h₁.const_mul ((d:ℝ)+1)).sub_const 1).const_mul c)
  have hright := (hs'.add ((hs.add hpr).mul_const B)).const_mul (D*d)
  rw [zero_add] at hleft
  rw [add_zero, one_mul] at hright
  apply le_of_tendsto_of_tendsto_of_frequently hleft hright
  unfold Low at hlow
  apply ((hlow.and_eventually (level_top.eventually_gt_atTop 0)).and_eventually
    (eventually_gt_atTop 1)).mono
  rintro k ⟨⟨⟨e, he, hb⟩, hℓ⟩, hk⟩
  have hx := scale_pos d hℓ
  have hprod : (r:ℝ)*(a*level k)*(D*scale d k)^d = log k := by
    calc
      _ = r*a*D^d * ((scale d k)^d * level k) := by rw [mul_pow]; ring
      _ = _ := by rw [hD', one_mul, scale_product hd hk hℓ]
  exact he.scale_bound hr (by omega) (blocks_pos ht hx) hM (mul_pos ha hℓ)
    (mul_lt_mul_of_pos_right hab hℓ) (mul_lt_mul_of_pos_right hbp hℓ)
    hD hc hcd hx hprod hb

end Label

end ComplexGap


end Directions.Critical
