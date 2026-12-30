module

public import Addenda.Asymptotics.Steps28Packing
public import Lift30.Background.Rigidity.Escape28Velocity

/-!
# Arithmetic tests on the observations of a dispersed sequence

The sequence is allowed repeated velocities. We assume linear vertical growth,
uniform separation, and dispersion away from any prescribed finite set of
velocities. No arithmetic assumption is needed to obtain the anchor frames.
-/

@[expose] public section
noncomputable section

open Finset Filter Polynomial

namespace Directions.BandGap.Escape28.Clock.Steps

open scoped Topology

variable {α ι : Type} [Fintype α] [Fintype ι]
    {v : α → ℝ} {w : ι → ℝ} {x y : ℕ → ℝ} {k d R R' : ℕ} {t : ℝ}

structure Strip (x y : ℕ → ℝ) : Prop where
  bound : ∃ B : ℝ, 0 < B ∧ ∀ i, |x i| ≤ B ∧ |y i| ≤ B*(i+1:ℝ)
  separated : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ |x i-x j| + |y i-y j|
  spread : Dispersed x

theorem Strip.escape (h : Strip x y) : Tendsto (fun i => |y i|) atTop atTop := by
  obtain ⟨B,_,hb⟩ := h.bound
  obtain ⟨δ,hd,hs⟩ := h.separated
  apply tendsto_atTop.2
  intro C
  by_contra h
  have hf : ∃ᶠ i in atTop, (x i,y i) ∈ Set.Icc (-B) B ×ˢ Set.Icc (-C) C :=
    (show ∃ᶠ i in atTop, ¬ C ≤ |y i| by simpa only [Filter.Frequently,not_not] using h).mono fun i hi =>
      ⟨abs_le.mp (hb i).1,abs_le.mp (not_le.mp hi).le⟩
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hf
  have h₁ := hz.comp (tendsto_add_atTop_nat 1)
  have hu := (((continuous_fst.tendsto z).comp hz).sub
    ((continuous_fst.tendsto z).comp h₁)).abs.add
      (((continuous_snd.tendsto z).comp hz).sub ((continuous_snd.tendsto z).comp h₁)).abs
  have hh := ge_of_tendsto hu (Eventually.of_forall (fun i =>
    hs (φ i) (φ (i+1)) (hφ (Nat.lt_succ_self i)).ne))
  simp at hh
  exact hd.not_ge hh

/-- The arithmetic argument only needs pointwise distinct observations
and escape from every bounded rectangle. Uniform separation is sufficient
but can fail for samples centered at a single observer. -/
structure ProperStrip (x y : ℕ → ℝ) : Prop where
  bound : ∃ B : ℝ, 0 < B ∧ ∀ i, |x i| ≤ B ∧ |y i| ≤ B*(i+1:ℝ)
  distinct : ∀ i j, x i = x j → y i = y j → i = j
  escape : Tendsto (fun i => |y i|) atTop atTop
  spread : Dispersed x

theorem Strip.proper (h : Strip x y) : ProperStrip x y := by
  refine ⟨h.bound,?_,h.escape,h.spread⟩
  intro i j hij h'
  by_contra hne
  obtain ⟨s,hs',hsep⟩ := h.separated
  have hp := hsep i j hne
  rw [hij,h',sub_self,sub_self,abs_zero,zero_add] at hp
  exact hs'.not_ge hp

theorem ProperStrip.regular (h : ProperStrip x y) (d : ℕ) : Regular x y d := by
  classical
  obtain ⟨B,_,hb⟩ := h.bound
  have avoid (P : ℝ[X]) (hp : P ≠ 0) :
      ∃ z, P.eval z ≠ 0 ∧ ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (x ∘ f) atTop (𝓝 z) := by
    let S := (finite_setOfPred_isRoot hp).toFinset
    obtain ⟨δ,hd,hh⟩ := h.spread.late S
    let U := {z : ℝ | ∀ u ∈ S, δ ≤ |z-u|}
    have hc : IsClosed U := by
      unfold U
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun u => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    have hf : ∃ᶠ i in atTop, x i ∈ Set.Icc (-B) B ∩ U :=
      hh.mono (fun i hu => ⟨abs_le.mp (hb i).1,hu⟩)
    obtain ⟨z,hz,f,hf',he⟩ := (isCompact_Icc.inter_right hc).tendsto_subseq' hf
    refine ⟨z,?_,f,hf',he⟩
    intro h0
    have ht := hz.2 z (by simpa [S,Polynomial.IsRoot] using h0)
    rw [sub_self,abs_zero] at ht
    exact hd.not_ge ht
  intro P Q _ _ he
  have hq : Q = 0 := by
    by_contra hn
    obtain ⟨z,hz,f,hf,ht⟩ := avoid Q hn
    have hp := (P.continuous.tendsto z).comp ht
    have hq := (Q.continuous.tendsto z).comp ht
    have hlim : Tendsto (fun i => y (f i)) atTop (𝓝 (-P.eval z/Q.eval z)) := by
      apply (hp.neg.div hq hz).congr'
      filter_upwards [hq.eventually_ne hz] with i hi
      exact (div_eq_iff hi).mpr (by
        change -P.eval (x (f i)) = y (f i)*Q.eval (x (f i))
        linarith [he (f i)])
    have hu := hlim.abs.eventually (gt_mem_nhds (lt_add_one _))
    have hv := (h.escape.comp hf.tendsto_atTop).eventually (eventually_gt_atTop
      (|-P.eval z/Q.eval z|+1))
    obtain ⟨i,hi,hj⟩ := (hu.and hv).exists
    exact hi.not_ge hj.le
  refine ⟨?_,hq⟩
  by_contra hn
  obtain ⟨z,hz,f,_,ht⟩ := avoid P hn
  obtain ⟨i,hi⟩ := (((P.continuous.tendsto z).comp ht).eventually_ne hz).exists
  exact hi (by simpa [hq] using he (f i))

theorem InBox.mono (h : InBox w R t) (hr : R ≤ R') : InBox w R' t := by
  obtain ⟨m,hm,he⟩ := h
  exact ⟨m,fun i => (hm i).trans hr,he⟩

theorem Admitted.mono (h : Admitted v k d w R t) (hr : R ≤ R') :
    Admitted v k d w R' t := by
  obtain ⟨ha,m,hm,hb,he⟩ := h
  exact ⟨ha,m,hm,fun i => (hb i).trans hr,fun j => (he j).mono hr⟩

/-- The same interface represents a point and the difference of two points
of equal velocity. Only the finite anchor set is used in each test. -/
def Observed (g : α → ℝ) (x y : ℕ → ℝ) (I : Finset ℕ) (R : ℕ) (t : ℝ) : Prop :=
  ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
    ∀ i ∈ I, ∃ r : ℝ, (t-x i)*r = u+v*y i ∧ InBox g R r

theorem ProperStrip.tests (h : ProperStrip x y) (g : α → ℝ) (k d : ℕ) :
    ∃ (I : Finset ℕ) (β : Type) (_ : Fintype β) (c : β → ℝ), ∀ R t,
      Observed g x y I R t → ∃ m, Tested k (d+1) c R t m := by
  classical
  obtain ⟨I,_,hr⟩ := (h.regular (d+1)).restrict
  obtain ⟨β,hβ,c,hc⟩ := frame_tests g hr k
  refine ⟨I,β,hβ,c,?_⟩
  rintro R t ⟨u,v,hu,hw⟩
  choose r he hs using fun i : I => hw i.val i.property
  exact hc R r t u v he hu hs

theorem ProperStrip.profile (h : ProperStrip x y) (g : α → ℝ) :
    ∃ (I : Finset ℕ) (A : ℕ → ℝ → Prop) (a C : ℕ),
      Counts A a C ∧ (∀ {r s z}, r ≤ s → A r z → A s z) ∧
      ∀ n t, Observed g x y I (n^(a+2)) t → A n t := by
  obtain ⟨J,β,hβ,v,hv⟩ := h.tests g 0 0
  obtain ⟨k,a,hk,ha⟩ := subpower v
  let d := (a+2)*k
  obtain ⟨I,γ,hγ,c,hc⟩ := h.tests g k d
  obtain ⟨C,hC⟩ := ha (a+2) (d+1) (Nat.succ_pos _) (Nat.le_succ d) γ c
  refine ⟨J ∪ I,fun n t => Admitted v k (d+1) c (n^(a+2)) t,a,C,hC,?_,?_⟩
  · intro r s z hrs hz
    exact hz.mono (Nat.pow_le_pow_left hrs _)
  rintro n t ⟨u,r,hu,hw⟩
  obtain ⟨m,hm⟩ := hv (n^(a+2)) t ⟨u,r,hu,fun i hi => hw i (mem_union_left _ hi)⟩
  exact ⟨ratio_of_test hm,hc _ t ⟨u,r,hu,fun i hi => hw i (mem_union_right _ hi)⟩⟩

theorem Strip.regular (h : Strip x y) (d : ℕ) : Regular x y d :=
  h.proper.regular d

theorem Strip.tests (h : Strip x y) (g : α → ℝ) (k d : ℕ) :
    ∃ (I : Finset ℕ) (β : Type) (_ : Fintype β) (c : β → ℝ), ∀ R t,
      Observed g x y I R t → ∃ m, Tested k (d+1) c R t m :=
  h.proper.tests g k d

theorem Strip.profile (h : Strip x y) (g : α → ℝ) :
    ∃ (I : Finset ℕ) (A : ℕ → ℝ → Prop) (a C : ℕ),
      Counts A a C ∧ (∀ {r s z}, r ≤ s → A r z → A s z) ∧
      ∀ n t, Observed g x y I (n^(a+2)) t → A n t :=
  h.proper.profile g

end Directions.BandGap.Escape28.Clock.Steps
