module

public import Directions.Rotation.Kinetic27Transverse

/-!
# Relative two-scale estimates and existence of limits
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {f g : ℝ → ℝ} {C ε δ : ℝ}

def Compares (f : ℝ → ℝ) (C ε : ℝ) : Prop :=
  ∀ᶠ p in (𝓝[≠] (0:ℝ)) ×ˢ (𝓝[≠] (0:ℝ)), f p.1 ≤ C * f p.2 + ε

def Relative (f : ℝ → ℝ) (C : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → Compares f C ε

theorem Compares.add (h : Compares f C ε) (k : Compares g C δ) :
    Compares (fun x => f x + g x) C (ε+δ) := by
  unfold Compares at *
  filter_upwards [h,k] with p hp hq
  linarith only [hp,hq]

theorem Relative.add (h : Relative f C) (k : Relative g C) :
    Relative (fun x => f x + g x) C := by
  intro ε he
  have h' := (h _ (half_pos he)).add (k _ (half_pos he))
  rwa [add_halves] at h'

theorem Compares.bounded (h : Compares f C ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝[≠] (0:ℝ), f x ≤ M := by
  obtain ⟨P,hp,Q,hq,hu⟩ := eventually_prod_iff.mp h
  obtain ⟨y,hy⟩ := hq.exists
  exact ⟨max (C*f y+ε) 1,lt_max_of_lt_right one_pos,
    hp.mono fun _ hx => (hu hx hy).trans (le_max_left _ _)⟩

theorem limit_of_relative (h : ∀ C : ℝ, 1 < C → Relative f C) :
    ∃ l : ℝ, Tendsto f (𝓝[≠] 0) (𝓝 l) := by
  obtain ⟨M,hm,hM⟩ := (h 2 (by norm_num) 1 one_pos).bounded
  suffices hc : Cauchy (map f (𝓝[≠] 0)) from CompleteSpace.complete hc
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  obtain ⟨P,hp,Q,hq,hu⟩ := eventually_prod_iff.mp
    (h (1+ε/(4*M)) (lt_add_of_pos_right _ (by positivity)) _ (half_pos he))
  let S := {x | P x ∧ Q x ∧ f x ≤ M}
  have hs : S ∈ 𝓝[≠] (0:ℝ) := hp.and (hq.and hM)
  have hb (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) : f x-f y < ε := by
    have h₁ := hu hx.1 hy.2.1
    have h₂ := mul_le_mul_of_nonneg_left hy.2.2 (by positivity : 0 ≤ ε/(4*M))
    rw [show ε/(4*M)*M = ε/4 by field_simp] at h₂
    change f x ≤ (1+ε/(4*M))*f y+ε/2 at h₁
    linarith only [h₁,h₂,he]
  refine ⟨f '' S,image_mem_map hs,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [Real.dist_eq,abs_sub_lt_iff]
  exact ⟨hb x y hx hy,hb y x hy hx⟩

theorem divided_puncture {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun h : ℝ => h/a) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa only [zero_div] using
      (show Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const a
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  exact div_ne_zero hx ha

end Directions.Kinetic
