/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudRead

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

open _root_.Lift30
namespace Secants

variable {S : Set ℝ} {T : Set MacroPoint} {G : ℝ → ℝ} {p q r : MacroPoint} {y : ℝ × ℝ}

def central (T : Set MacroPoint) : Set MacroPoint := {p | p ∈ T ∧ |p.1| ≤ 5}

theorem Arc.central_compact (h : Arc S T G) : IsCompact (central T) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro z hz
  let U := Set.Icc (-5:ℝ) 5 ×ˢ S
  have hu : IsCompact U := isCompact_Icc.prod h.compact
  have hv (n : ℕ) : (base ∘ z) n ∈ U :=
    ⟨abs_le.mp (hz n).2,h.inside _ (hz n).1 ((hz n).2.trans (by norm_num))⟩
  obtain ⟨y,hy,φ,hφ,ht⟩ := hu.isSeqCompact hv
  obtain ⟨f,hf,hr⟩ := h.local_read (y:=y) (abs_le.mpr hy.1) hy.2
  have hh : Tendsto (z ∘ φ) atTop (𝓝 (f y)) := by
    apply (hf.tendsto.comp ht).congr'
    filter_upwards [ht.eventually hr] with n hn
    exact hn _ (hz (φ n)).1 rfl ((hz (φ n)).2.trans (by norm_num))
  have hc : IsClosed (central T) :=
    h.closed.inter (isClosed_le continuous_fst.abs continuous_const)
  exact ⟨_,hc.mem_of_tendsto hh (Eventually.of_forall fun n => hz (φ n)),φ,hφ,hh⟩

theorem Arc.full (h : Arc S T G) {x v : ℝ} (hx : |x| < 5) (hv : v ∈ S) :
    ∃ a b, (x,v,a,b) ∈ central T := by
  have hx' : ∀ᶠ y : ℝ × ℝ in 𝓝 (x,v), |y.1| < 5 :=
    continuous_fst.continuousAt.abs.eventually_lt continuousAt_const hx
  have he : (x,v) ∈ closure (base '' central T) := by
    rw [mem_closure_iff_frequently]
    apply ((mem_closure_iff_frequently.mp
      (h.dense _ _ (hx.le.trans (by norm_num)) hv)).and_eventually hx').mono
    rintro _ ⟨⟨z,hz,rfl⟩,hz'⟩
    exact ⟨z,⟨hz,hz'.le⟩,rfl⟩
  rw [(h.central_compact.image base_cont).isClosed.closure_eq] at he
  rcases he with ⟨⟨a,b,c,d⟩,ha,he⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨c,d,ha⟩

theorem Arc.macro (h : Arc S T G) :
    MacroSupport (fun x v a b => (x,v,a,b) ∈ central T) S G := by
  refine ⟨h.speed,fun _ _ => h.full,?_,?_⟩
  · let m := fun p : MacroPoint => max |p.2.2.1| |p.2.2.2|
    have hc : Continuous m := by unfold m; fun_prop
    obtain ⟨M,hM⟩ := (h.central_compact.image hc).bddAbove
    exact ⟨M,fun _ _ _ _ _ _ hp => max_le_iff.mp (hM (Set.mem_image_of_mem m hp))⟩
  intro x y v w a b a' b' hx hy _ _ hne hp hq ht
  have he := h.identity _ hp.1 _ hq.1 (hx.le.trans (by norm_num)) (hy.le.trans (by norm_num))
    (sub_ne_zero.mpr hne) ht
  exact ((div_eq_iff (sub_ne_zero.mpr hne)).mp he).trans (mul_comm _ _)

end Secants
end Directions.BandGap.Lift.Rank.Wild
