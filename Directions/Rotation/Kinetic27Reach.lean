module

public import Directions.Rotation.Kinetic27Compact

/-!
# Removal of the exceptional time in the path limit
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {M : Motion} {A B x s a b δ : ℝ} {f g : ℝ → ℝ} {L : Filter CurvePair}

theorem PathLimit.stationary (h : PathLimit M a b δ A B x f g L) (hd : 0 < δ)
    (hs : s ∈ Ioo A B) (ht : LocalSteps M a b s (f s)) :
    ∀ᶠ t in 𝓝 s, g t = g s := by
  have : L.NeBot := h.ne
  obtain ⟨r,hr,hv⟩ := ht.nearby (h.data.2.1.range s) hd hs.2
  have he : ∀ᶠ p in L, |p.1 s-f s| < r := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h.fst s) r hr
  filter_upwards [Ioo_mem_nhds hs.1 hs.2,Metric.ball_mem_nhds s (half_pos hr)] with t ht' ht''
  rw [Metric.mem_ball,Real.dist_eq] at ht''
  have h₁ : s ∈ Icc A B := Ioo_subset_Icc_self hs
  have h₂ : t ∈ Icc A B := Ioo_subset_Icc_self ht'
  have h₃ : |s-s| < r/2 := by rw [sub_self,abs_zero]; exact half_pos hr
  apply tendsto_nhds_unique_of_eventuallyEq (h.snd t) (h.snd s)
  filter_upwards [he,h.approx _ (half_pos hr)] with p hp hp'
  obtain ⟨κ,hκ,_,h'⟩ := hp'
  have hu := fun z hz => hv p.1 h'.rank hp z κ hz (hκ.trans (half_lt_self hr))
  rcases le_total t s with hts|hst
  · exact h'.locally_constant hu hκ h₂ h₁ hts ht'' h₃
  exact (h'.locally_constant hu hκ h₁ h₂ hst h₃ ht'').symm

theorem PathLimit.free (h : PathLimit M a b δ A B x f g L) (hd : 0 < δ)
    (hAB : A < B) (hr : Regular M a b) (hs : s ∈ Icc A B) : g s = g A := by
  have he := hr f g h.data.2.1 h.data.2.2.1 A B hAB (fun _ => h.stationary hd)
  exact le_antisymm ((h.data.2.2.2 hs.2).trans he.le) (h.data.2.2.2 hs.1)

def Reach (M : Motion) (b e A B x : ℝ) (f : ℝ → ℝ) : Prop :=
  f A = x ∧ Continuous f ∧ (∀ t, f t ∈ Icc (0:ℝ) 1) ∧
    ∀ t ∈ Icc A B, M.gap A x t (f t) ≤ b*(M.clock t-M.clock A)+e

theorem PathLimit.reach (h : PathLimit M a b δ A B x f g L) (hd : 0 < δ)
    (hAB : A < B) (hr : Regular M a b) : Reach M b ((a+2)*δ) A B x f := by
  have : L.NeBot := h.ne
  obtain ⟨hf,hrank,_,_⟩ := h.data
  refine ⟨hf,hrank.speed.continuous,hrank.range,fun t ht => ?_⟩
  have hg := h.free hd hAB hr ht
  have hlim := ((tendsto_const_nhds
    (x := b*(M.clock t-M.clock A)) (f := L)).add
    (((h.snd t).sub (h.snd A)).const_mul 2)).add_const ((a+2)*δ)
    |>.add (((h.fst t).sub_const (f t)).abs)
  simp only [hg,sub_self,mul_zero,add_zero,abs_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [h.approx 1 one_pos] with p hp
  obtain ⟨κ,_,hx,hp⟩ := hp
  have hu := hp.partialCost t ht
  rw [hx] at hu
  have hv := M.same t (hp.rank.range t) (hrank.range t)
  rw [abs_sub_comm] at hv
  exact (M.triangle A x t (p.1 t) t (f t)).trans (add_le_add hu hv)

theorem Regular.travel (hr : Regular M a b) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hAB : A < B) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ f : ℝ → ℝ, Reach M b ((a+2)*δ) A B x f := by
  obtain ⟨f,g,L,h⟩ := path_limit M ha hb hd hAB.le hx
  exact ⟨f,h.reach hd hAB hr⟩

end Directions.Kinetic
