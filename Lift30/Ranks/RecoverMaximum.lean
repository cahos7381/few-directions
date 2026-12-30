module

public import Lift30.Ranks.RecoverPattern

/-! # A globally maximal gap and finite fibers of the calibrated clock -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Recover

variable {d : Diagram} {v : ℤ → ℝ} {t X U : Clock} {θ : Ratios}

theorem maximum (hb : Between v) (hi : Injective v) (hs : Windows d v v)
    (hv : ∀ i, |v i| ≤ 1) (h₀ : ∀ i, d.rank 0 i = i) (hd : d.Drifts v)
    (hm : Ranked d X) (ht : Layered θ t) (he : Realizes d t X U) :
    ∃ h, Peak θ h := by
  obtain ⟨s,hr⟩ := ht.observes
  obtain ⟨a,b,c,f,ε,h⟩ := hb.four hi
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((h.forward hs hv h₀ hd).and (h.backward hs hv h₀ hd))
  let R := M+2
  obtain ⟨k,_,_,hk⟩ := hr.scale.pass_max (-(R:ℤ)) R (by omega)
  have hp (n : ℕ) : hr.scale.Pass k (-(R+n:ℕ)) (R+n:ℕ) := by
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      obtain ⟨a,b,c,f,p,q⟩ := (hM (R+n+1) (by omega)).1
      obtain ⟨a',b',c',f',p',q'⟩ := (hM (R+n) (by omega)).2
      have hu := p.next hd hm ht he hr (h:=k) (fun e hl hu => ih e (by omega) (by omega)) (by omega) q
      have hl := p'.prev hd hm ht he hr (h:=k) (fun e hl hu => ih e hl (by omega)) (by omega) q'
      intro e h₁ h₂
      rcases eq_or_ne e (-(R+n:ℕ)-1 : ℤ) with hh|hh
      · exact hh.symm ▸ hl
      rcases eq_or_ne e (((R+n+1:ℕ):ℤ)-1) with hh'|hh'
      · exact hh'.symm ▸ hu
      exact ih _ (by omega) (by omega)
  exact ⟨k,fun e => hp (e.natAbs+2) _ (by omega) (by omega)⟩

def Peaks (θ : Ratios) :=
  (∃ e, Peak θ e) ∧ (∃ᶠ e in atTop, Peak θ e) ∧ ∃ᶠ e in atTop, Peak θ (-e)

theorem Peaks.strict (h : Peaks θ) (ht : Observes θ t) {i : ℤ} (hi : Peak θ i) :
    dial θ i < dial θ (i+1) := by
  have hu := (ht.calibrate hi).unit ht.reads
  have hm : Monotone (dial θ) := (ht.calibrate (pivot_peak h.1)).mono ht.reads
  apply lt_of_le_of_ne (hm (show i ≤ i+1 by omega))
  intro he
  rw [ht.convert (pivot_peak h.1) hi,ht.convert (pivot_peak h.1) hi i] at hu
  unfold dial at he
  rw [he,sub_self] at hu
  exact zero_ne_one hu

theorem Peaks.fiber (h : Peaks θ) (ht : Observes θ t) (i : ℤ) :
    {j | dial θ j = dial θ i}.Finite := by
  obtain ⟨a,ha,h₁⟩ := frequently_atTop.mp h.2.1 i
  obtain ⟨b,hb,h₂⟩ := frequently_atTop.mp h.2.2 (1-i)
  have h₃ := h.strict ht h₁
  have h₄ := h.strict ht h₂
  have hm : Monotone (dial θ) := (ht.calibrate (pivot_peak h.1)).mono ht.reads
  refine (Set.finite_Icc (-b) a).subset ?_
  intro j hj
  change dial θ j = dial θ i at hj
  constructor
  · by_contra! h'
    exact (hm h'.le).not_gt (hj ▸ h₄.trans_le (hm (show -b+1 ≤ i by omega)))
  by_contra! h'
  have hh := (hm ha).trans_lt (h₃.trans_le (hm (show a+1 ≤ j by omega)))
  exact hh.ne hj.symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → Ratios}
  {F : Flow Ω} {V : Ω → ℤ → ℝ}

theorem peak_events (hm : F.Marked μ V R) (hs : F.Stationary μ) :
    Stationary μ (fun i => {ω | Peak (R ω) i}) := by
  refine ⟨hm.ratios.peak,?_⟩
  intro j
  refine ⟨_,hs.time j,?_⟩
  filter_upwards [hm.shift j 0] with ω hω i
  have hr := hω.2
  rw [Flow.root,F.space.zero] at hr
  change Peak (R ω) (j+i) ↔ Peak (R (F.time.move j ω)) i
  refine ⟨fun hp e => ?_,fun h => hr.peak h⟩
  rw [hr]
  exact hp _

theorem peaks [IsFiniteMeasure μ] (hm : F.Marked μ V R) (hs : F.Stationary μ) :
    ∀ᵐ ω ∂μ, (∃ i, Peak (R ω) i) → Peaks (R ω) := by
  have hp := peak_events hm hs
  filter_upwards [hp.unbounded,hp.reflect.unbounded] with ω h₁ h₂ he
  refine ⟨he,h₁ he,h₂ ?_⟩
  obtain ⟨i,hi⟩ := he
  exact ⟨-i,by simpa only [neg_neg,Set.mem_ofPred] using hi⟩

end Directions.BandGap.Lift.Rank.Recover
