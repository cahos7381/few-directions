module

public import Directions.Rotation.Kinetic27Nearby

/-!
# Pointwise compactness of the rank and exceptional time
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {M : Motion} {A B x a b δ κ : ℝ} {f g : ℝ → ℝ}

abbrev CurvePair := (ℝ → ℝ) × (ℝ → ℝ)

structure PathLimit (M : Motion) (a b δ A B x : ℝ) (f g : ℝ → ℝ) (L : Filter CurvePair) :
    Prop where
  ne : L.NeBot
  fst : ∀ s : ℝ, Tendsto (fun p : CurvePair => p.1 s) L (𝓝 (f s))
  snd : ∀ s : ℝ, Tendsto (fun p : CurvePair => p.2 s) L (𝓝 (g s))
  approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in L,
    ∃ κ : ℝ, κ < ε ∧ p.1 A = x ∧ Approx M a b δ κ B A B p.1 p.2

theorem path_limit (M : Motion) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hAB : A ≤ B) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ (f g : ℝ → ℝ) (L : Filter CurvePair), PathLimit M a b δ A B x f g L := by
  have hs (κ : ℝ) : ∃ p : CurvePair, 0 < κ →
      p.1 A = x ∧ p.2 A = 0 ∧ Approx M a b δ κ B A B p.1 p.2 := by
    by_cases hk : 0 < κ
    · obtain ⟨f,g,hf,hg,h⟩ := greedy M ha hb hd hk hAB hx
      exact ⟨(f,g),fun _ => ⟨hf,hg,h⟩⟩
    exact ⟨(0,0),fun h => (hk h).elim⟩
  choose U hu using hs
  let X : Set (ℝ → ℝ) := {f | ∀ s, f s ∈ Icc (0:ℝ) 1}
  let T (s : ℝ) := |M.clock s - M.clock A|
  let Y : Set (ℝ → ℝ) := {g | ∀ s, g s ∈ Icc (-T s) (T s)}
  have hX : IsCompact X := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hY : IsCompact Y := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmem : X ×ˢ Y ∈ map U (𝓝[>] (0:ℝ)) := by
    change ∀ᶠ κ in 𝓝[>] (0:ℝ), U κ ∈ X ×ˢ Y
    filter_upwards [eventually_mem_nhdsWithin] with κ hk
    obtain ⟨_,hg,h⟩ := hu κ hk
    refine ⟨h.rank.range,fun s => abs_le.mp ?_⟩
    have hb := h.speed.abs s A
    rw [hg,sub_zero,one_mul] at hb
    exact hb
  obtain ⟨⟨f,g⟩,_,hn⟩ := hX.prod hY (le_principal_iff.mpr hmem)
  let L := 𝓝 (f,g) ⊓ map U (𝓝[>] (0:ℝ))
  have hp : Tendsto (fun p : CurvePair => p) L (𝓝 (f,g)) := tendsto_id.mono_left inf_le_left
  rw [nhds_prod_eq] at hp
  refine ⟨f,g,L,hn,tendsto_pi_nhds.mp hp.fst,tendsto_pi_nhds.mp hp.snd,?_⟩
  intro ε he
  apply Eventually.filter_mono (show L ≤ map U (𝓝[>] (0:ℝ)) from inf_le_right)
  rw [eventually_map]
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds] with κ hk hk'
  exact ⟨κ,hk',(hu κ hk).1,(hu κ hk).2.2⟩

variable {L : Filter CurvePair}

theorem PathLimit.eventual (h : PathLimit M a b δ A B x f g L) :
    ∀ᶠ p in L, p.1 A = x ∧ RankPath M a p.1 ∧ Timed M 1 p.2 ∧ Monotone p.2 := by
  filter_upwards [h.approx 1 one_pos] with p hp
  obtain ⟨κ,_,hx,ht⟩ := hp
  exact ⟨hx,ht.rank,ht.speed,ht.mono⟩

theorem PathLimit.data (h : PathLimit M a b δ A B x f g L) :
    f A = x ∧ RankPath M a f ∧ Timed M 1 g ∧ Monotone g := by
  have : L.NeBot := h.ne
  refine ⟨tendsto_nhds_unique (h.fst _) (tendsto_const_nhds.congr'
    (h.eventual.mono fun _ h => h.1.symm)),⟨?_,?_⟩,?_,?_⟩
  · intro s
    exact isClosed_Icc.mem_of_tendsto (h.fst _) (h.eventual.mono fun _ h => h.2.1.range _)
  · intro s t hst
    exact le_of_tendsto (((h.fst t).sub (h.fst s)).abs)
      (h.eventual.mono fun _ h => h.2.1.speed _ _ hst)
  · intro s t hst
    exact le_of_tendsto (((h.snd t).sub (h.snd s)).abs)
      (h.eventual.mono fun _ h => h.2.2.1 _ _ hst)
  intro s t hst
  exact le_of_tendsto_of_tendsto (h.snd s) (h.snd t)
    (h.eventual.mono fun _ h => h.2.2.2 hst)

end Directions.Kinetic
