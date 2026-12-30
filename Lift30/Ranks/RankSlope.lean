/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankPush

/-!
# Positive finite and equal two-sided growth by the covering argument
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {u : ℤ → ℝ} {a b : ℝ}

theorem not_reach (h : ¬Reach u a 0) (hab : a < b) :
    ∀ᶠ n in atTop, avg u n < b := by
  unfold Reach leap at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((u i-u 0-a*i)/(b-a))),eventually_gt_atTop i.toNat] with n hn hn'
  have hlt := hi ((n-i:ℤ).toNat) ((n-i:ℤ).toNat) (by omega) le_rfl
  rw [show i+(((n-i:ℤ).toNat):ℤ) = n by omega] at hlt
  have he : (((n-i:ℤ).toNat):ℝ) = (n:ℝ)-i := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub,Int.cast_natCast]
  rw [he] at hlt
  exact (div_lt_iff₀ (show 0 < (n:ℝ) by
    exact_mod_cast (show 0 < n by omega))).mpr
    (by linarith only [hlt,(div_lt_iff₀ (sub_pos.mpr hab)).mp hn])

theorem Linear.bounded (h : Linear u) : BddAbove {a | Low u a} := by
  obtain ⟨R,hR⟩ := h
  refine ⟨R,?_⟩
  intro a ha
  change Low u a at ha
  obtain ⟨n,hn,hh,hn'⟩ := (ha.1.and (hR.and (eventually_gt_atTop 0))).exists
  exact hn.le.trans ((div_le_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn')).mpr hh)

def Regular (u : ℤ → ℝ) : Prop :=
  ∀ q : ℚ, Reach u q 0 → Supply u q 0

def Slope (u : ℤ → ℝ) (a : ℝ) : Prop :=
  Tendsto (avg u) atTop (𝓝 a) ∧ Tendsto (avg (turn u)) atTop (𝓝 a)

theorem Regular.upper (h : Regular u) (hu : Monotone u)
    (ha : 0 < a) (hm : ∀ c, Low u c → c ≤ a) (hb : a < b) :
    ∀ᶠ n in atTop, avg u n < b := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hb
  apply not_reach _ hq'
  intro he
  obtain ⟨c,hc,hc'⟩ := exists_between hq
  exact hc.not_ge (hm c ((h q he).low hu (ha.trans hq) hc'))

theorem Regular.slope (h : Regular u) (ht : Regular (turn u)) (hu : Monotone u)
    (hl : Linear u) (hp : ∃ a : ℝ, 0 < a ∧ Low u a) :
    ∃ a : ℝ, 0 < a ∧ Slope u a := by
  let A := {a | Low u a}
  obtain ⟨b,hb,hb'⟩ := hp
  have ha : 0 < sSup A := lt_csSup_of_lt hl.bounded hb' hb
  have hm : ∀ c, Low u c → c ≤ sSup A := fun _ hc => le_csSup hl.bounded hc
  have hx (c : ℝ) (hc : c < sSup A) : Low u c := by
    obtain ⟨e,he,hce⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨b,hb'⟩) hc
    change Low u e at he
    exact ⟨he.1.mono fun _ h' => hce.trans h',he.2.mono fun _ h' => hce.trans h'⟩
  have hm' : ∀ c, Low (turn u) c → c ≤ sSup A := by
    intro c hc
    exact hm c (by simpa only [show turn (turn u) = u by ext; simp [turn]] using hc.rev)
  have ht' : Monotone (turn u) := fun _ _ hl => neg_le_neg (hu (neg_le_neg hl))
  refine ⟨_,ha,tendsto_order.mpr ⟨fun c hc => (hx c hc).1,?_⟩,
    tendsto_order.mpr ⟨fun c hc => (hx c hc).2,?_⟩⟩
  · exact fun c hc => h.upper hu ha hm hc
  exact fun c hc => ht.upper ht' ha hm' hc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U τ : Ω → ℤ → ℝ} {D : Ω → Diagram} {X : Ω → ℤ → ℝ}

theorem SpaceLaw.regular (h : SpaceLaw μ U τ) : ∀ᵐ ω ∂μ, Regular (U ω) :=
  ae_all_iff.mpr fun q => h.supply q 0

theorem SpaceLaw.slope (h : SpaceLaw μ U τ) (hm : MarkLaw μ D X) :
    ∀ᵐ ω ∂μ, ∀ v, Physical (D ω) (X ω) (U ω) (τ ω) v →
      ∃ a : ℝ, 0 < a ∧ Slope (U ω) a := by
  filter_upwards [h.regular,h.turn.regular,h.gaps.escapes,h.supply 0 1,h.linear hm]
    with ω hi ht he hs hl v hp
  have hp' := (hs (.positive (he hp.position hp.nonflat).1)).positive hp.position
  exact hi.slope ht hp.position (hl v hp) hp'

end Directions.BandGap.Lift.Rank
