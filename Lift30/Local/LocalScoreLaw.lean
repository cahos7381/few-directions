module

public import Lift30.Local.LocalScore
public import Lift30.Flows.CloudContradiction

/-! # From the marked local empirical law to the single-window contradiction

The local state may contain arbitrarily many additional marks. All that
is read from it is a bounded continuous score cylinder at each truncation
level, with its affine calibration in the limiting measure.
-/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology Finset MeasureTheory

variable {I J : Type*} {D : PairCloud I J} {G : SortedGrid D}

/-- The normalization is by the square of the macroscopic scale. The
measure can therefore have a finite total mass different from one. -/
structure LocalScoreLaw (G : SortedGrid D) (Ω : Type*)
    [TopologicalSpace Ω] [MeasurableSpace Ω] where
  μ : Measure Ω
  finite : IsFiniteMeasure μ
  times : ℕ → Finset ℤ
  tag : J → ℤ
  injective : Function.Injective tag
  covers : ∀ᶠ n in atTop, ∀ j, |D.t n j| < 3/2 → tag j ∈ times n
  sample : ℕ → ℤ → ℕ → Ω
  weak : ∀ f : C(Ω,ℝ), Tendsto (fun n =>
    (∑ j ∈ times n, ∑ i ∈ range (G.width n), f (sample n j i)) / (D.radius n)^2)
      atTop (𝓝 (∫ ω, f ω ∂μ))
  score : ℝ → Ω → ℕ → ℝ
  cont : ∀ B : ℝ, 0 < B → ∀ s, Continuous (fun ω => score B ω s)
  bounded : ∀ B : ℝ, 0 < B → ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂μ, ∀ i, |score B ω i| ≤ M
  affine : ∀ B : ℝ, 0 < B → ∀ᵐ ω ∂μ, CalibratedRow (score B ω)
  agrees : ∀ B : ℝ, 0 < B → ∀ m : ℕ, ∀ᶠ n in atTop,
    ∀ j, |D.t n j| < 3/2 → |D.c n j| ≤ B →
      ∀ i < G.width n, ∀ s < m,
        score B (sample n (tag j) i) s = G.rowScore n j (i+s)

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

namespace LocalScoreLaw

variable (P : LocalScoreLaw G Ω)
include P

theorem small_blocks : G.SmallBlocks := by
  classical
  let : IsFiniteMeasure P.μ := P.finite
  intro B hB ε hε
  have hm := calibrated_integral (P.cont B hB) (P.bounded B hB) (P.affine B hB)
  obtain ⟨m,hm₀,hm'⟩ := ((eventually_gt_atTop 0).and (hm.eventually_lt_const hε)).exists
  let f : C(Ω,ℝ) := ⟨fun ω => |blockMean m (P.score B ω) 0|,continuous_abs_block (P.cont B hB) m⟩
  refine ⟨m,hm₀,?_⟩
  filter_upwards [P.covers,P.agrees B hB m,(P.weak f).eventually_lt_const hm']
    with n hcover he hsmall
  intro L hL
  let g := fun j => ∑ i ∈ range (G.width n), f (P.sample n j i)
  have hs : L.image P.tag ⊆ P.times n := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact hcover j (hL j hj).1
  have h₀ : (∑ j ∈ L, G.blockError n m j) = ∑ j ∈ L.image P.tag, g j := by
    rw [sum_image P.injective.injOn]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    change |blockMean m (G.rowScore n j) i| =
      |blockMean m (P.score B (P.sample n (P.tag j) i)) 0|
    congr 1
    unfold blockMean
    congr 1
    apply sum_congr rfl
    intro s hsm
    rw [zero_add]
    exact (he j (hL j hj).1 (hL j hj).2 i (mem_range.mp hi) s (mem_range.mp hsm)).symm
  rw [h₀]
  have hnonneg : ∀ j, 0 ≤ g j := fun _ => sum_nonneg (fun _ _ => abs_nonneg _)
  apply (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hnonneg j)).trans
  exact ((div_lt_iff₀ (sq_pos_of_pos (D.pos n))).mp hsmall).le

theorem no_witness {K : Set MacroPoint} {S : Set ℝ} {s t r η δ β γ : ℝ}
    {k : ℕ → J} {τ : J → ℝ} {W : Set J} {L : ℕ → Finset J}
    (hK : IsCompact K) (hm : D.MomentData) (hi : D.InsideMass K) (hu : D.UpperMass K)
    (hs : ∀ v ∈ S, |v| ≤ 1)
    (hfull : ∀ x v, |x| < 5 → v ∈ S → ∃ a b, (x,v,a,b) ∈ K)
    (hs₁ : s ∈ S) (hs₂ : t ∈ S) (hs₃ : r ∈ S) (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r)
    (hδ : 0 < δ) (hη : 0 < η) (hr : D.RichLabel k δ η)
    (hβ : 0 < β) (hγ : 0 < γ)
    (ht : ∀ n j, D.t n j = τ j/D.radius n)
    (hL : ∀ n j, j ∈ L n → j ∈ W ∧ |τ j| ≤ D.radius n)
    (hunit : ∀ n, HeavyBound τ (D.c n) W (D.radius n) 1)
    (hwitness : ∀ n, SingleWitness τ (D.c n) W (L n) (D.radius n) β γ (k n)) :
    False := by
  obtain ⟨v,hv,hne⟩ : ∃ v ∈ S, v ≠ 0 := by
    by_cases h : s = 0
    · exact ⟨t,hs₂,by rw [← h]; exact hst.symm⟩
    exact ⟨s,hs₁,h⟩
  obtain ⟨F,κ,hp⟩ := D.profile_exists hm hi
    ⟨v,hs v hv,hne,fun x hx => hfull x v hx hv⟩
  have hmean := G.mean_approx hm P.small_blocks hp
  exact D.no_witness hK (D.lower_of_inside hi) hu hmean hp.1 hs hfull hs₁ hs₂ hs₃
    hst hsr htr hδ hη hr hβ hγ ht hL hunit hwitness

end LocalScoreLaw

end Lift30
