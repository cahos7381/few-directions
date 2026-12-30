/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalFieldScale
public import Lift30.Local.LocalAffinePoint
public import Lift30.Local.LocalClockEscape
public import Lift30.Local.LocalPaired
public import Lift30.Local.LocalPlace

/-!
# The alternative at an escaping place

This applies both to complex embeddings and to ultrametric completions.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

attribute [local instance] pointMetric pointMeasurable pointBorel

variable {E K : Type} [NormedField E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [Field K]
    {μ : Measure (ℝ × E)} [IsProbabilityMeasure μ] {p : Rank.Profile}
    {r : CrossingRow} {q : r.Schedule} {c : ℕ → ℝ × E}
    {N : ℕ → ℕ} {B : ℕ → E} {V Y S : ℤ → E}
    {Q D : ℤ → K × K} {φ : K →+* E}

theorem ClockAnnulus.scaleLaw (ha : ClockAnnulus atTop N (fun n => ‖B n‖) S)
    (hc : DenseRange c) (ht : Tendsto N atTop atTop) (hn : ∀ n, 0 < N n)
    (hspeed : ∀ᵐ p ∂μ, |p.1| ≤ 1) (hd : Tendsto (fun n => ‖B n‖) atTop atTop)
    (hm : ComparisonSample c μ atTop N r q V Y (fun _ => 0)) (hS : RelativeClock atTop N S)
    (hlink : ∀ i j, i ≠ j → Y i-Y j = (V i-V j)*S (r.label i j))
    (hx : AtomlessAxis μ) (hv : ∀ y : E, ∀ᵐ p ∂μ, p.2 ≠ y) : Tail.ScaleLaw μ := by
  let H (z : OnePoint E) := ‖unpoint z‖
  let d (v w : E) := pointAffine (w-v) 0
  have he : {z | 0 < H z} = OnePoint.some '' {x : E | x ≠ 0} := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [H,unpoint]
    | coe x => simp [H,unpoint]
  have hu : IsOpen {z | 0 < H z} := by
    rw [he,OnePoint.isOpen_image_coe]
    exact isOpen_ne_fun continuous_id continuous_const
  refine ha.field_scale (B := B) (H := H) (d := d) hc ht hn hspeed hd
    OnePoint.continuous_coe point_inclusion measurable_unpoint.norm hu
    (fun x h => norm_pos_iff.mpr h) hm hS hlink hx hv ?_ ?_ ?_ ?_
  · exact measurable_pointAffine (measurable_fst.snd.sub measurable_fst.fst)
      measurable_const measurable_snd
  · intro v w h z
    exact continuousAt_pointAffine (continuous_fst.snd.sub continuous_fst.fst).continuousAt
      continuousAt_const continuous_snd.continuousAt (sub_ne_zero.mpr h.symm)
  · intro v w _ z
    induction z using OnePoint.rec with
    | infty => simp [H,d,unpoint,pointAffine]
    | coe x => simp [H,d,unpoint,pointAffine,norm_mul,dist_eq_norm,norm_sub_rev w v]
  intro v w x
  simp [d,pointAffine]

theorem LocalPaired.result (h : LocalPaired p V Y N)
    (hp : Tail.RankInput p.grid p.V p.U p.T)
    (hN : StrictMono N) (hn : ∀ n, 0 < N n)
    (hS : RelativeClock atTop N S) (hz : ClockEscape N S)
    (hlink : ∀ i j, i ≠ j → Y i-Y j = (V i-V j)*S (p.grid.hit i j))
    (hd : ProjectiveClock φ (fun j => (D j).1) (fun j => (D j).2) S) :
    LocalResult p Q D φ := by
  obtain ⟨s,hs,η,r,q,c,hc,_,hl,hm,hspeed,hx,hv,hsupp,ht⟩ := h
  have ht' := (hN.comp hs).tendsto_atTop
  obtain ⟨a,ha,he⟩ := hp.clock_annulus_index ht hv hlink ht' (hz.comp hs.tendsto_atTop)
  have hlink' (i j : ℤ) (hij : i ≠ j) : Y i-Y j = (V i-V j)*S (r.label i j) := by
    rw [hl i j hij,hlink i j hij]
  have hscale := he.scaleLaw (B := fun n => S (a n)) hc ht' (fun n => hn (s n))
    hspeed ha hm (hS.comp hs.tendsto_atTop) hlink' hx hv
  exact Or.inr ⟨η,inferInstance,V,Y,S,hscale,hsupp,hd,hlink⟩

variable {Ω : Type} [MeasurableSpace Ω] {F : Rank.Flow Ω} {P : Ω → Rank.Profile}
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {v y s : Ω → ℤ → E} {q d : Ω → ℤ → K × K}

theorem LocalPairing.escape_result (h : LocalPairing E)
    (hp : LocalRowLaw F ρ P) (hv : StableHorizontal F ρ v)
    (hy : ∀ i, Measurable (fun ω => y ω i)) (hstep : StationarySize ρ (fun ω => stepSize (y ω)))
    (hs : ∀ j, Measurable (fun ω => s ω j)) (hz : ∀ᵐ ω ∂ρ, s ω 0 = 0)
    (ht : RecenteredClock ρ s) (he : ClockMeanEscape ρ s)
    (hlink : ∀ᵐ ω ∂ρ, ∀ i j, i ≠ j → y ω i-y ω j = (v ω i-v ω j)*s ω ((P ω).grid.hit i j))
    (hd : ∀ᵐ ω ∂ρ, ProjectiveClock φ (fun j => (d ω j).1) (fun j => (d ω j).2) (s ω)) :
    ∀ᵐ ω ∂ρ, LocalResult (P ω) (q ω) (d ω) φ := by
  obtain ⟨N,hN,hn,hw⟩ := he.sample ht hz hs
  filter_upwards [hp.input,h hp hv hy hstep hN hn,hw,hlink,hd] with ω hi hm hs' hl hd'
  exact hm.result hi hN hn hs'.2 hs'.1 hl hd'

end Directions.BandGap.Lift
