module

public import Directions.Rotation.Kinetic27Greedy

/-!
# The strict local step prevents nearby exceptional increments
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {M : Motion} {A B x y s t a b δ κ : ℝ} {f g : ℝ → ℝ}

theorem Jump.nearby (h : Jump M a b δ s x t y) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s,x),
      |M.clock t-M.clock p.1| < δ ∧
      |y-x| + |p.2-x| + a*|M.clock p.1-M.clock s| < a*|M.clock t-M.clock p.1| ∧
      M.gap s x t y + |p.2-x| + (a+2)*|M.clock p.1-M.clock s| < b*|M.clock t-M.clock p.1| := by
  have hm : Continuous (fun p : ℝ × ℝ => M.clock p.1) := M.cont.comp continuous_fst
  have h₁ : Continuous (fun p : ℝ × ℝ => |M.clock t-M.clock p.1|) :=
    (continuous_const.sub hm).abs
  have h₂ : Continuous (fun p : ℝ × ℝ => |M.clock p.1-M.clock s|) :=
    (hm.sub continuous_const).abs
  have h₃ : Continuous (fun p : ℝ × ℝ => |p.2-x|) :=
    (continuous_snd.sub continuous_const).abs
  have h₄ : Continuous (fun p : ℝ × ℝ => |y-x| + |p.2-x| + a*|M.clock p.1-M.clock s|) :=
    (continuous_const.add h₃).add (continuous_const.mul h₂)
  have h₅ : Continuous
      (fun p : ℝ × ℝ => M.gap s x t y + |p.2-x| + (a+2)*|M.clock p.1-M.clock s|) :=
    (continuous_const.add h₃).add (continuous_const.mul h₂)
  refine ((h₁.tendsto _).eventually (eventually_lt_nhds h.2.1)).and (Eventually.and
    (h₄.continuousAt.eventually_lt (continuous_const.mul h₁).continuousAt ?_)
    (h₅.continuousAt.eventually_lt (continuous_const.mul h₁).continuousAt ?_))
  · simpa only [sub_self,abs_zero,mul_zero,add_zero] using h.2.2.1
  simpa only [sub_self,abs_zero,mul_zero,add_zero] using h.2.2.2

theorem LocalSteps.nearby (h : LocalSteps M a b s x) (hx : x ∈ Icc (0:ℝ) 1)
    (hd : 0 < δ) (hs : s < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℝ → ℝ, RankPath M a f → |f s-x| < ε →
      ∀ u κ : ℝ, |u-s| < ε → κ < ε → Available M a b δ κ B u (f u) := by
  obtain ⟨t,y,ht,hb,hj⟩ := h.exists hd hs
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp hj.nearby
  refine ⟨min r ((t-s)/2),lt_min hr (half_pos (sub_pos.mpr ht)),?_⟩
  intro f hf hfs u κ hus hk
  have h₀ : dist (u,f s) (s,x) < r := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_lt (lt_min_iff.mp hus).1 (lt_min_iff.mp hfs).1
  obtain ⟨h₁,h₂,h₃⟩ := hu h₀
  have h₄ : |f u-x| ≤ |f s-x| + a*|M.clock u-M.clock s| := by
    linarith only [abs_sub_le (f u) (f s) x,hf.speed.abs u s]
  have ht' : u+κ ≤ t := by
    linarith only [(lt_min_iff.mp hk).2,(abs_lt.mp (lt_min_iff.mp hus).2).2]
  refine ⟨t,y,ht',hb.le,hj.1,h₁,?_,?_⟩
  · rw [abs_sub_comm] at h₄
    linarith only [h₂,h₄,abs_sub_le y x (f u)]
  have hh := M.compare u t (hf.range u) hx s y
  rw [abs_sub_comm x,abs_sub_comm (M.clock s)] at hh
  linarith only [hh,h₃,h₄]

theorem Approx.locally_constant (h : Approx M a b δ κ B A B f g) {r : ℝ}
    (hr : ∀ z, |z-s| < r → Available M a b δ κ B z (f z)) (hk : κ < r/2)
    {u v : ℝ} (hu : u ∈ Icc A B) (hv : v ∈ Icc A B) (huv : u ≤ v)
    (h₁ : |u-s| < r/2) (h₂ : |v-s| < r/2) :
    g u = g v := by
  apply (h.mono huv).eq_or_lt.resolve_right
  intro he
  obtain ⟨z,_,hzu,hzv,hn⟩ := h.witness _ _ hu.1 huv hv.2 he
  apply hn (hr z ?_)
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith only [hzu,hzv,hk,h₁.1,h₁.2,h₂.1,h₂.2]

end Directions.Kinetic
