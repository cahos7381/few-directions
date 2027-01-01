/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverInput
public import Frontier.Windows.AngleNear

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection Rank.Wild.Drawing
open scoped Pointwise

variable {P Z : Finset ℂ} {E : Finset (ℂ × ℂ)} {x y z u p : ℂ}
  {H S T k K q D L J b B : ℕ} {A F Λ α : ℝ}

/-- Only selected observer directions are tested. The multiplier A is chosen
before the scale, with the factor k reserved for the length of a line packet. -/
structure Gate (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (H T S k : ℕ) (A F : ℝ) : Prop where
  positive : 0 < S
  fits : H*T ≤ (lines P).card
  compare : ∀ ⦃x y p : ℂ⦄, (x,y) ∈ E → (x,p) ∈ E →
    ∀ ⦃h d : ℕ⦄, 0 < h → h ≤ H → d < (slopeSet P).card →
      Close h (tick P x y) d → Close (h*T) (tick P x y) (tick P x p) →
      reach x y ≤ F * reach x p ∧
        ∀ i < (slopeSet P).card, (h:ℝ) * |tilt P i - slope x p| ≤
          64*(A*k*F)*|tilt P d - slope x p| → Close S (tick P x p) i

theorem length_pos (P : Finset ℂ) (x u y : ℂ) : 0 < length P (x,u) y := by
  unfold length
  exact Nat.succ_pos _

theorem length_close (P : Finset ℂ) (x u y : ℂ) :
    Close (length P (x,u) y) (tick P x y) (tick P x u) := by
  simp only [Close,length]
  omega

theorem tick_wrap (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hz : z ∈ P) (he : x ≠ z) :
    code (z-x) = wrap (tilt P (tick P x z)) := by
  have he' : Wiring.Edge P (tick P x z) x z := ⟨hx,hz,he,rfl⟩
  rw [he'.tilt_eq]
  rcases lt_or_gt_of_ne (hc.re_ne hx hz he) with hh|hh
  · exact (slope_code hh).symm
  rw [code_sub_swap,slope_symm]
  exact (slope_code hh).symm

theorem tick_of_code (hc : Rank.Projection.Clean P)
    (hx : x ∈ P) (hz : z ∈ P) (hu : u ∈ P) (he : x ≠ z) (he' : x ≠ u)
    (hh : code (z-x) = code (u-x)) : tick P x z = tick P x u := by
  rw [tick_wrap hc hx hz he,tick_wrap hc hx hu he'] at hh
  have h₁ : Wiring.Edge P (tick P x z) x z := ⟨hx,hz,he,rfl⟩
  have h₂ : Wiring.Edge P (tick P x u) x u := ⟨hx,hu,he',rfl⟩
  rw [h₁.tilt_eq,h₂.tilt_eq] at hh
  rw [tick,tick,wrap_injective hh]

theorem closest_on_ray (hc : Rank.Projection.Clean P)
    (hx : x ∈ P) (hu : u ∈ P) (he : x ≠ u) :
    ∃ z ∈ P, x ≠ z ∧ tick P x z = tick P x u ∧ reach x z ≤ reach x u ∧
      z ∈ neighborsOn P 1 x (code (z-x)) := by
  let V := ray P x (code (u-x))
  have hv : u ∈ V := mem_filter.mpr ⟨hu,he,rfl⟩
  obtain ⟨z,hz,hm⟩ := exists_min_image V (reach x) ⟨u,hv⟩
  obtain ⟨hp,hn,hh⟩ := mem_filter.mp hz
  refine ⟨z,hp,hn,tick_of_code hc hx hp hu hn he hh,hm u hv,?_⟩
  rw [hh]
  apply mem_filter.mpr
  refine ⟨hz,card_le_one_iff_subset_singleton.mpr ⟨z,?_⟩⟩
  intro y hy
  obtain ⟨hv',hb⟩ := mem_filter.mp hy
  obtain ⟨hy,_,_⟩ := mem_filter.mp hv'
  have h := hm y hv'
  simp only [reach,Complex.sub_re] at h
  apply mem_singleton.mpr
  apply hc.sep hy hp
  rcases hb with ⟨hl,hr⟩|⟨hl,hr⟩
  · rw [abs_of_pos (by linarith),abs_of_pos (by linarith)] at h
    linarith
  rw [abs_of_neg (by linarith),abs_of_neg (by linarith)] at h
  linarith

theorem Gate.sector (hg : Gate P E H T S k A F) (hc : Rank.Projection.Clean P)
    (hE : E ⊆ P.offDiag) (he : (x,y) ∈ E) (hp : (x,p) ∈ E)
    (hu : u ∈ P) (hn : x ≠ u) (hA : 1 ≤ A)
    (hl : length P (x,u) y ≤ H)
    (hm : 64 * (A * k * F) ≤ (length P (x,u) y:ℝ))
    (hclose : Close (length P (x,u) y*T) (tick P x y) (tick P x p))
    (hz : z ∈ P) (ht : x ≠ z → tick P x z = tick P x u)
    (hr : (length P (x,u) y:ℝ) * reach x z ≤ A * k * reach x y) :
    z ∈ Angles.sector P S p (tick P p x/S) := by
  by_cases heq : x = z
  · subst z
    exact sector_mem hz hg.positive ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  obtain ⟨hx,hp',hne⟩ := mem_offDiag.mp (hE hp)
  have h₁ : Wiring.Edge P (tick P x u) x u := ⟨hx,hu,hn,rfl⟩
  have h₂ : Wiring.Edge P (tick P x p) x p := ⟨hx,hp',hne,rfl⟩
  obtain ⟨hd,ha⟩ := hg.compare he hp (length_pos ..) hl h₁.bound (length_close ..) hclose
  let h : ℝ := length P (x,u) y
  let ρ := A*k*F/h
  have hpos : 0 < h := by unfold h; exact_mod_cast length_pos P x u y
  have hρ : 64 * ρ ≤ 1 := by
    unfold ρ
    rw [← mul_div_assoc,div_le_iff₀ hpos,one_mul]
    exact hm
  have hr' : |(z-x).re| ≤ ρ * |(p-x).re| := by
    unfold ρ
    rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm _ h]
    have ha₀ : 0 ≤ A := by linarith
    have hr'' := hr.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    rw [←mul_assoc] at hr''
    exact hr''
  have hn' : |(p-x).re| ≤ 32*|(p-x).re| := by linarith [abs_nonneg (p-x).re]
  obtain ⟨hpz,hh⟩ := projected hc hx hp' hz hne heq (hc.re_ne hx hp' hne) hn' hr' hρ
  have h₃ : Wiring.Edge P (tick P p z) p z := ⟨hp',hz,hpz,rfl⟩
  have h₄ : Wiring.Edge P (tick P x z) x z := ⟨hx,hz,heq,rfl⟩
  rw [tick_symm P p x]
  apply sector_mem hz hg.positive
  apply ha _ h₃.bound
  rw [h₃.tilt_eq,←ht heq,h₄.tilt_eq]
  unfold ρ at hh
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm _ h] at hh
  exact hh

end Directions.BandGap.Lift.Angles
