/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# A stationary partition cannot center its root at all large scales

Conditioning on the length is unnecessary. On each fixed-length layer,
a forward shift by one third of the length embeds the centered event
measure-theoretically into the non-centered event on that same layer.
-/

@[expose] public section
open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace Directions.BandGap.Lift.Rank

def Center (a b : ℕ) : Prop :=
  10 ≤ a+b ∧ 2*(a+b) ≤ 5*a ∧ 5*a ≤ 3*(a+b)

theorem move_center {a b L : ℕ} (hc : Center a b) (hl : a+b = L) :
    L/3 < b ∧ ¬ Center (a+L/3) (b-L/3) := by
  unfold Center at *
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
    {U : Set Ω} {A B : Ω → ℕ}

def Centered (U : Set Ω) (A B : Ω → ℕ) : Set Ω :=
  {ω | ω ∈ U ∧ Center (A ω) (B ω)}

def Moves (μ : Measure Ω) (T : Ω → Ω) (U : Set Ω) (A B : Ω → ℕ) : Prop :=
  ∀ j : ℕ, ∀ᵐ ω ∂μ, ω ∈ U → j < B ω →
    T^[j] ω ∈ U ∧ A (T^[j] ω) = A ω + j ∧ B (T^[j] ω) = B ω - j

theorem measurable_centered (hU : MeasurableSet U) (ha : Measurable A) (hb : Measurable B) :
    MeasurableSet (Centered U A B) := by
  have hs : MeasurableSet {p : ℕ × ℕ | Center p.1 p.2} := Set.to_countable _ |>.measurableSet
  exact hU.inter (hs.preimage (ha.prodMk hb))

theorem Moves.half (h : Moves μ T U A B) (ht : MeasurePreserving T μ μ)
    (hU : MeasurableSet U) (ha : Measurable A) (hb : Measurable B) :
    μ (Centered U A B) + μ (Centered U A B) ≤ μ U := by
  let G := Centered U A B
  have hg : MeasurableSet G := measurable_centered hU ha hb
  let S (L : ℕ) := G ∩ {ω | A ω + B ω = L}
  let F (L : ℕ) := (U \ G) ∩ {ω | A ω + B ω = L}
  have hm (L : ℕ) : MeasurableSet (F L) := by
    have hf : Measurable (fun ω => A ω + B ω) :=
      (measurable_of_countable (fun x : ℕ × ℕ => x.1+x.2)).comp (ha.prodMk hb)
    exact (hU.diff hg).inter (measurableSet_eq_fun hf measurable_const)
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro L M hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => hne (h₁.2.symm.trans h₂.2)
  have hle (L : ℕ) : μ (S L) ≤ μ (F L) := by
    rw [← (ht.iterate (L/3)).measure_preimage (hm L).nullMeasurableSet]
    apply measure_mono_ae
    filter_upwards [h (L/3)] with ω hw
    intro hω
    obtain ⟨⟨hu,hc⟩,hl⟩ := hω
    change A ω + B ω = L at hl
    obtain ⟨hj,hn⟩ := move_center hc hl
    obtain ⟨hu',ha',hb'⟩ := hw hu hj
    refine ⟨⟨hu',fun hh => hn ?_⟩,?_⟩
    · rw [← ha',← hb']
      exact hh.2
    change A (T^[L/3] ω) + B (T^[L/3] ω) = L
    rw [ha',hb']
    omega
  have hG : μ G ≤ μ (U \ G) := by
    calc
      _ ≤ μ (⋃ L, S L) := measure_mono fun ω hw => Set.mem_iUnion.mpr ⟨_,hw,rfl⟩
      _ ≤ ∑' L, μ (S L) := measure_iUnion_le _
      _ ≤ ∑' L, μ (F L) := tsum_le_tsum hle
      _ = μ (⋃ L, F L) := (measure_iUnion hd hm).symm
      _ ≤ μ (U \ G) := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)
  calc
    _ ≤ μ G + μ (U \ G) := add_le_add le_rfl hG
    _ = μ (G ∪ U \ G) := (measure_union Set.disjoint_sdiff_right (hU.diff hg)).symm
    _ ≤ μ U := measure_mono (Set.union_subset (fun _ h => h.1) Set.sdiff_subset)

theorem vanishing_of_eventually_half [IsFiniteMeasure μ] {S : ℕ → Set Ω}
    (h : ∀ n, μ (S n) + μ (S n) ≤ μ U)
    (he : ∀ᵐ ω ∂μ, ω ∈ U → ∀ᶠ n in atTop, ω ∈ S n) : μ U = 0 := by
  let F (n : ℕ) := {ω | ∀ m ≥ n, ω ∈ S m}
  have hm : Monotone F := fun _ _ hnm _ hw k hk => hw k (hnm.trans hk)
  have hu : μ U ≤ μ (⋃ n, F n) := by
    apply measure_mono_ae
    filter_upwards [he] with ω hw hx
    exact Set.mem_iUnion.mpr (eventually_atTop.mp (hw hx))
  have ht := tendsto_measure_iUnion_atTop (μ:=μ) hm
  have hh : μ (⋃ n, F n) + μ (⋃ n, F n) ≤ μ U := by
    apply le_of_tendsto (ht.add ht)
    filter_upwards with n
    have hs : μ (F n) ≤ μ (S n) := measure_mono fun _ hw => hw n le_rfl
    exact (add_le_add hs hs).trans (h n)
  have hw : μ U + μ U ≤ μ U + 0 := (add_le_add hu hu).trans (hh.trans_eq (add_zero _).symm)
  exact nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_left (measure_ne_top _ _) hw)

theorem stationary_not_centered [IsFiniteMeasure μ] {a b : ℕ → Ω → ℕ}
    (ht : MeasurePreserving T μ μ) (hU : MeasurableSet U)
    (ha : ∀ H, Measurable (a H)) (hb : ∀ H, Measurable (b H))
    (hm : ∀ H, Moves μ T U (a H) (b H))
    (he : ∀ᵐ ω ∂μ, ω ∈ U → ∀ᶠ H in atTop, Center (a H ω) (b H ω)) :
    μ U = 0 := by
  apply vanishing_of_eventually_half (fun H => (hm H).half ht hU (ha H) (hb H))
  filter_upwards [he] with ω hw hu
  exact (hw hu).mono fun _ hh => ⟨hu,hh⟩

end Directions.BandGap.Lift.Rank
