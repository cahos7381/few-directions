module

public import Directions.Reduction.BandGapTangentMesh

/-!
# Compactness gives uniform stability of reconstruction from a direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

/-- On K the observer and the direction determine the other endpoint. -/
def Observable (K : Set (ℂ × ℂ)) : Prop :=
  (∀ e ∈ K, e.1 ≠ e.2) ∧
  ∀ e ∈ K, ∀ f ∈ K, e.1 = f.1 →
    code (e.2-e.1) = code (f.2-f.1) → e.2 = f.2

def Near (K : Set (ℂ × ℂ)) (δ : ℝ) (e : ℂ × ℂ) : Prop :=
  ∃ a ∈ K, dist e a < δ

def Stable (K : Set (ℂ × ℂ)) (δ r : ℝ) : Prop :=
  ∀ e f, Near K δ e → Near K δ f → e.1 = f.1 →
    dist (code (e.2-e.1)) (code (f.2-f.1)) < δ →
    e.1 ≠ e.2 ∧ ‖e.2-f.2‖ < r

theorem near_tendsto {X : Type} [MetricSpace X] {x y : ℕ → X} {a : X} {t : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 0))
    (hy : ∀ i, dist (y i) (x i) < t i) : Tendsto y atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := ht.add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [add_zero] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun i =>
    (dist_triangle _ (x i) _).trans (add_le_add_left (hy i).le _)) h

theorem compact_stable (hk : IsCompact K) (ho : Observable K) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ Stable K δ r := by
  by_contra h
  have hf (i : ℕ) := show ¬ Stable K (grain i) r from fun hs =>
    h ⟨_,(grain_range i).1,hs⟩
  unfold Stable at hf
  push Not at hf
  choose x y hx hy hobs hdir hbad using hf
  unfold Near at hx hy
  choose a ha hax using hx
  choose b hb hby using hy
  obtain ⟨p, hp, φ, hm, hφ⟩ := (hk.prod hk).tendsto_subseq
    (x := fun i => (a i,b i)) (fun i => ⟨ha i,hb i⟩)
  have hg := grain_limit.comp hm.tendsto_atTop
  have hx' : Tendsto (x ∘ φ) atTop (𝓝 p.1) := near_tendsto hφ.fst_nhds hg (fun i => hax _)
  have hy' : Tendsto (y ∘ φ) atTop (𝓝 p.2) := near_tendsto hφ.snd_nhds hg (fun i => hby _)
  have he := tendsto_nhds_unique_of_eventuallyEq hx'.fst_nhds hy'.fst_nhds
    (Eventually.of_forall fun i => hobs _)
  have hn₁ := ho.1 _ hp.1
  have hn₂ := ho.1 _ hp.2
  have hd₁ := (code_cont (sub_ne_zero.mpr hn₁.symm)).tendsto.comp (hx'.snd_nhds.sub hx'.fst_nhds)
  have hd₂ := (code_cont (sub_ne_zero.mpr hn₂.symm)).tendsto.comp (hy'.snd_nhds.sub hy'.fst_nhds)
  have he' := tendsto_nhds_unique hd₁ (near_tendsto hd₂ hg (fun i => hdir _))
  have ht := ho.2 _ hp.1 _ hp.2 he he'
  have hc := (hx'.snd_nhds.sub hy'.snd_nhds).norm
  rw [ht, sub_self, norm_zero] at hc
  obtain ⟨i, hi, hi'⟩ := (((hx'.fst_nhds.sub hx'.snd_nhds).eventually_ne
    (sub_ne_zero.mpr hn₁)).and (hc.eventually_lt_const hr)).exists
  exact (hbad (φ i) (sub_ne_zero.mp hi)).not_gt hi'

end BandGap

end Directions
