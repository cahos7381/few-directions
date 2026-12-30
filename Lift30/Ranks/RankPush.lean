/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankTiling

/-!
# A reachable average at every site bounds both lower limits
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank

def Reach (u : ℤ → ℝ) (a b : ℝ) : Prop :=
  ∀ i : ℤ, ∃ N, leap u a b N i

def Supply (u : ℤ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ n : ℕ in atTop,
    ∃ B : Finset ℤ, (B.card:ℝ) ≤ ε*n ∧
      ∀ k ∈ Tail.axis n, k ∉ B → leap u a b N k

variable {u : ℤ → ℝ} {a b : ℝ}

theorem Reach.positive (he : Tendsto u atTop atTop) : Reach u 0 1 := by
  intro i
  obtain ⟨k,hk,hk'⟩ := ((he.eventually (eventually_ge_atTop (1+u i))).and
    (eventually_gt_atTop i)).exists
  refine ⟨(k-i).toNat,(k-i).toNat,by omega,le_rfl,?_⟩
  rw [show i+((k-i).toNat:ℤ) = k by omega,zero_mul,zero_add]
  linarith only [hk]

theorem Supply.low (h : Supply u a 0) (hu : Monotone u) (ha : 0 < a)
    (hb : b < a) : Low u b := by
  let ε := (a-b)/(2*a)
  have he : 0 < ε := div_pos (sub_pos.mpr hb) (by positivity)
  obtain ⟨N,hN⟩ := h ε he
  have he' : 2*a*ε = a-b := mul_div_cancel₀ _ (by positivity)
  rw [Low,← eventually_and]
  filter_upwards [hN,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*a*N/(a-b))),eventually_gt_atTop 0] with n hn hn' hn''
  obtain ⟨B,hB,hb'⟩ := hn
  apply tile_interval hu ha.le N n B hb' _ hn''
  have hh := (div_lt_iff₀ (sub_pos.mpr hb)).mp hn'
  linarith only [hh,congrArg (fun x : ℝ => x*n) he',mul_le_mul_of_nonneg_left hB ha.le]

theorem Supply.positive (h : Supply u 0 1) (hu : Monotone u) :
    ∃ a : ℝ, 0 < a ∧ Low u a := by
  obtain ⟨N,hN⟩ := h (1/4) (by norm_num)
  let a := 1/((N:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a/2,by positivity,?_⟩
  rw [Low,← eventually_and]
  filter_upwards [hN,eventually_gt_atTop (4*N)] with n hn hn'
  obtain ⟨B,hB,hb⟩ := hn
  apply tile_interval hu ha.le N n B (fun k hk he => (hb k hk he).rate) _ (by omega)
  have hn'' : 4*(N:ℝ) < n := by exact_mod_cast hn'
  linarith only [mul_lt_mul_of_pos_left hn'' ha,mul_le_mul_of_nonneg_left hB ha.le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U τ : Ω → ℤ → ℝ}

theorem SpaceLaw.supply (h : SpaceLaw μ U τ) (a b : ℝ) :
    ∀ᵐ ω ∂μ, Reach (U ω) a b → Supply (U ω) a b := by
  let P := fun N ω => leap (U ω) a b N
  have hs : ∀ᵐ ω ∂μ, Thin (late P) ω := by
    apply late_thin h
    · intro N i
      unfold P leap
      rw [Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro m
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (measurableSet_le measurable_const ((h.positions _).sub (h.positions _))))
    · intro M N hl ω i he
      obtain ⟨m,hm,hM,h'⟩ := he
      exact ⟨m,hm,hM.trans hl,h'⟩
    intro k ω ω' _ ht N i
    simp only [P,leap,ht,add_assoc]
  filter_upwards [hs] with ω hw hr ε he
  obtain ⟨N,hN⟩ := hw.small he
  refine ⟨N,?_⟩
  filter_upwards [hN] with n hn
  refine ⟨_,hn,?_⟩
  intro k hk hn'
  by_contra he'
  exact hn' (mem_filter.mpr ⟨hk,he',hr k⟩)

omit [IsFiniteMeasure μ] in
theorem SpaceLaw.turn (h : SpaceLaw μ U τ) :
    SpaceLaw μ (fun ω => turn (U ω)) τ := by
  refine ⟨fun i => (h.positions (-i)).neg,h.times,?_⟩
  intro k
  obtain ⟨T,ht,hm⟩ := h.move (-k)
  refine ⟨T,ht,?_⟩
  filter_upwards [hm] with ω hw
  refine ⟨hw.1,?_⟩
  intro i j
  simp only [Rank.turn,neg_add]
  linarith only [hw.2 (-i) (-j)]

end Directions.BandGap.Lift.Rank
