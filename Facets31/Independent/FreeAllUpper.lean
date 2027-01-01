/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeights

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres
variable {T : Finset Point} {p z w : Point} {A W : Finset ℂ}
variable {d r k n b s : ℕ} {S : Finset Chart} {a : ℝ}

theorem levels_upper (hd : 0<d) (s b : ℕ) {a : ℝ} (ha : cost d (s-1)<a) :
    ∀ᶠ k : ℕ in atTop, ∀ {T : Finset Point} {p z : Point},
      Base T p z → T.card=s+1 → (heights T).card≤d+1 → ∀ W : Finset ℂ, W.card≤b →
      ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ value d k (excess A T)<a := by
  let ε := (a-cost d (s-1))/3
  have he : 0<ε := by unfold ε;linarith
  filter_upwards [Wulff.uniform hd (s-1) (s+1) b he,add_overhead d (s+1) ((s+1)^2) he,
    loglog_top.eventually (eventually_gt_atTop 0)] with k hk hh hl T p z h hc hhg W hw
  obtain ⟨Q,hq⟩ := level_axes h hhg
  obtain ⟨v,hv⟩ := shifts h hc
  have hs : ∀ g∈family T p z, g.2=0 ∨ ∃ j, g.2=v j := by
    intro g hg
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
    exact hv w hw
  obtain ⟨B,hB,hk',hb⟩ := hk Q (family T p z) (W.image (coord p z)) v hq hs
    (card_image_le.trans hc.le) (card_image_le.trans hw)
  obtain ⟨A,hW,hA,ht⟩ := h.decode hB
  have h₁ := crude T p z B
  rw [hc,hk'] at h₁
  rw [hc] at ht
  refine ⟨A,hW,hA.trans hk',lt_of_le_of_lt (value_mono hl ht d) ?_⟩
  refine lt_of_lt_of_le (hh _ h₁) ?_
  change value d k (leakage T p z B) ≤ cost d (s-1)+ε at hb
  unfold ε at he hb ⊢
  linarith only [hb,he]


theorem all_upper (hd : 1≤d) (s b : ℕ) (ha : cost d (s-1)<a) :
    ∀ᶠ k : ℕ in atTop, ∀ {T : Finset Point}, (∀ w∈T,w.2≠0) →
      T.card=s+1 → (heights T).card≤d+1 → ∀ W : Finset ℂ, W.card≤b →
      ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ value d k (excess A T)<a := by
  have hp : 0<a := lt_of_le_of_lt (by unfold cost;positivity) ha
  have hp' : 0<a/2 := by positivity
  filter_upwards [levels_upper hd s b ha,parallel_uniform (s+1) b hd hp',
    add_overhead d (s+1) ((s+1)^2) hp',loglog_top.eventually (eventually_gt_atTop 0)]
    with k hu hv hh hl T he hc ht W hw
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<T.card)
  by_cases hr : ∃ z∈T,p.2≠z.2
  · obtain ⟨z,hz,hr⟩ := hr
    exact hu ⟨he,hp,hz,hr⟩ hc ht W hw
  push Not at hr
  have hs : ∀ g∈T.image (chart p),g.1=1 := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact (div_eq_one_iff_eq (he z hz)).mpr (hr z hz)
  obtain ⟨A,hW,hA,hj⟩ := hv _ hs (card_image_le.trans hc.le) W hw
  have h₁ := crude_chart T p A
  have h₂ := parallel_price (he _ hp) he A
  rw [hc,hA] at h₁
  rw [hc] at h₂
  refine ⟨A,hW,hA,lt_of_le_of_lt (value_mono hl h₂ d) ((hh _ h₁).trans_le ?_)⟩
  linarith only [hj]


end Free

end Levels

end ComplexGap

end Directions.Critical
