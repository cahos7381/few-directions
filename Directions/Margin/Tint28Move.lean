module

public import Directions.Margin.Tint28Cost
public import Directions.Reduction.BandGapAngularCompact

/-!
# Approximating the angle of every incidence uniformly over all marked subsets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open scoped Classical
open Sift
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}


open Metric

def Kernel (Z : ℂ × ℂ → ℂ) (u : (ℂ × ℂ) × ℂ) : ℝ :=
  ‖Z (u.1.1,u.2) - Z (u.1.2,u.2)‖^2

def Approx (Z : ℂ × ℂ → ℂ) (B δ ε : ℝ) : Prop :=
  ∀ x y d b : ℂ, ‖x‖ ≤ B → ‖y‖ ≤ B → ‖d‖ = 1 → ‖b‖ = 1 → dist d b ≤ δ →
    Kernel Z ((x,y),b) ≤ Kernel Z ((x,y),d) + ε

theorem approx_eventually (hc : Continuous Z) (B : ℝ) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {δ : ℝ}, δ < ρ → Approx Z B δ ε := by
  let K : Set ((ℂ × ℂ) × ℂ) :=
    (closedBall 0 B ×ˢ closedBall 0 B) ×ˢ closedBall 0 1
  have hk : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have ht : Continuous (Kernel Z) := by unfold Kernel; fun_prop
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous ht.continuousOn) ε he
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ x y d b hx hy hd hb hdb
  have hm (u : ℂ) (hu : ‖u‖ = 1) : ((x,y),u) ∈ K := by
    simpa [K,mem_closedBall,hu] using And.intro hx hy
  have hdist : dist ((x,y),b) ((x,y),d) < ρ := by
    rw [Prod.dist_eq,dist_self,dist_comm b d,max_eq_right dist_nonneg]
    exact hdb.trans_lt hδ
  have ha := h _ (hm _ hb) _ (hm _ hd) hdist
  rw [Real.dist_eq] at ha
  linarith [(abs_lt.mp ha).2]

theorem cost_step (h : Groups P A V E M δ) (hu : ∀ w, ‖Z w‖ = 1)
    (hb : ∀ p ∈ P, ‖p‖ ≤ B) (ha : Approx Z B δ ε) (he : 0 ≤ ε)
    (hd : d ∈ V) (hp : p ∈ E d) : toll A Z p ≤ charge A Z d p + ε := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (mem_filter.mp (h.subset d hd hp)).1
  have ht := ha _ _ _ _ (hb _ hx) (hb _ hy) (code_radius (h.labels hd))
    (code_radius (code_sub_mem hx hy hne)) (h.angle d hd p hp)
  by_cases h1 : p.1 ∈ A
  · by_cases h2 : p.2 ∈ A
    · simpa only [Kernel,toll,charge,shade,h1,h2,↓reduceIte] using ht
    simp [toll,charge,shade,h1,h2,hu,he]
  by_cases h2 : p.2 ∈ A <;> simp [toll,charge,shade,h1,h2,hu,he]

end BandGap.Tint

end Directions
