/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankTruncate

/-!
# Measurability and time covariance of the canonical block
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank

namespace Scale

variable {s s' : Scale} {H a b : ℕ}

def Next (s s' : Scale) : Prop := ∀ e h, s'.le e h ↔ s.le (e+1) (h+1)

theorem Next.cut (h : s.Next s') (H : ℕ) (e : ℤ) : s'.Cut H e ↔ s.Cut H (e+1) := by
  constructor
  · rintro ⟨p,q,hp,hq,hn,ht⟩
    refine ⟨p+1,q+1,by omega,by omega,by omega,?_⟩
    intro k hk hk'
    simpa using (h _ _).mp (ht (k-1) (by omega) (by omega))
  rintro ⟨p,q,hp,hq,hn,ht⟩
  refine ⟨p-1,q-1,by omega,by omega,by omega,?_⟩
  intro k hk hk'
  exact (h _ _).mpr (ht (k+1) (by omega) (by omega))

theorem Next.step (h : s.Next s') (hc : s.Block H a b) (hb : 1 < b) :
    s'.Block H (a+1) (b-1) := by
  constructor
  · omega
  · rw [h.cut,show -((a+1:ℕ):ℤ)-1+1 = -(a:ℤ)-1 by omega]
    exact hc.left
  · rw [h.cut,show ((b-1:ℕ):ℤ)-1+1=(b:ℤ)-1 by omega]
    exact hc.right
  intro k hk hk'
  rw [h.cut]
  exact hc.inside _ (by omega) (by omega)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {U : Set Ω}
    {S : Ω → Scale}

def Observable (S : Ω → Scale) : Prop :=
  ∀ e h, MeasurableSet {ω | (S ω).le e h}

private theorem msAll {I : Type*} [Countable I] {p : Ω → I → Prop}
    (h : ∀ i, MeasurableSet {ω | p ω i}) : MeasurableSet {ω | ∀ i, p ω i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem msExists {I : Type*} [Countable I] {p : Ω → I → Prop}
    (h : ∀ i, MeasurableSet {ω | p ω i}) : MeasurableSet {ω | ∃ i, p ω i} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

private theorem msAnd {p q : Ω → Prop} (hp : MeasurableSet {ω | p ω})
    (hq : MeasurableSet {ω | q ω}) : MeasurableSet {ω | p ω ∧ q ω} :=
  hp.inter hq

theorem Observable.cut (h : Observable S) (H : ℕ) (e : ℤ) :
    MeasurableSet {ω | (S ω).Cut H e} := by
  unfold Cut Pass
  apply msExists
  intro p
  apply msExists
  intro q
  refine msAnd (.const _) (msAnd (.const _) (msAnd (.const _) ?_))
  apply msAll
  intro k
  exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp (h k e))

theorem Observable.block (h : Observable S) (H a b : ℕ) :
    MeasurableSet {ω | (S ω).Block H a b} := by
  have he (s : Scale) : s.Block H a b ↔ 0 < b ∧ s.Cut H (-(a:ℤ)-1) ∧
      s.Cut H ((b:ℤ)-1) ∧ ∀ e : ℤ, -(a:ℤ) ≤ e → e < (b:ℤ)-1 → ¬s.Cut H e :=
    ⟨fun h => ⟨h.pos,h.left,h.right,h.inside⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  simp only [he]
  refine msAnd (.const _) (msAnd (h.cut ..) (msAnd (h.cut ..) ?_))
  apply msAll
  intro k
  exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp (h.cut H k).compl)

theorem Observable.ends (h : Observable S) (H : ℕ) :
    Measurable (fun ω => ((S ω).left H,(S ω).right H)) := by
  apply measurable_to_countable
  intro y
  convert h.block H ((S y).left H) ((S y).right H) using 1
  ext ω
  change ((S ω).left H,(S ω).right H) = ((S y).left H,(S y).right H) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h₁,h₂⟩
    change (S ω).Block H _ _
    rw [← h₁,← h₂]
    exact (S ω).root H
  exact fun he => ((S ω).root H).unique he

theorem moves (ht : MeasurePreserving T μ μ)
    (hs : ∀ᵐ ω ∂μ, ω ∈ U → T ω ∈ U ∧ (S ω).Next (S (T ω))) (H : ℕ) :
    Moves μ T U (fun ω => (S ω).left H) (fun ω => (S ω).right H) := by
  intro j
  induction j with
  | zero => exact ae_of_all μ (fun ω hw _ => ⟨hw,by simp,by simp⟩)
  | succ j ih =>
    filter_upwards [ih,(ht.iterate j).quasiMeasurePreserving.ae hs] with ω hw hu
    intro hω hj
    obtain ⟨hm,ha,hb⟩ := hw hω (by omega)
    obtain ⟨hu,he⟩ := hu hm
    have hh := he.step ((S (T^[j] ω)).root H) (by omega)
    obtain ⟨h₁,h₂⟩ := ((S (T (T^[j] ω))).root H).unique hh
    rw [Function.iterate_succ_apply']
    exact ⟨hu,by omega,by omega⟩

theorem null_of_reversals [IsFiniteMeasure μ] (ht : MeasurePreserving T μ μ)
    (hU : MeasurableSet U) (h : Observable S)
    (hs : ∀ᵐ ω ∂μ, ω ∈ U → T ω ∈ U ∧ (S ω).Next (S (T ω)))
    (hr : ∀ᵐ ω ∂μ, ω ∈ U → Reverses (S ω).left (S ω).right) : μ U = 0 :=
  no_reversals ht hU (fun H => (h.ends H).fst) (fun H => (h.ends H).snd)
    (moves ht hs) hr

end Scale
end Directions.BandGap.Lift.Rank
