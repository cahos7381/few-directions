module

public import Lift30.Flows.CloudSupport

/-! # Compact support controls one selected matching

A compact support and the pointwise secant identity give a common open
tube of good pairs. A matching with a positive density of participants
must have an edge whose two endpoints are in that tube. -/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology

variable {I J : Type*} {K : Set MacroPoint} {S : Set ℝ} {F : ℝ → ℝ}
    {δ η ε : ℝ} {k : ℕ → J}

namespace PairCloud

variable (D : PairCloud I J)

theorem macro_support (hK : IsCompact K) (hl : D.LowerMass K) (hm : D.MeanApprox F)
    (hF : Continuous F) (hs : ∀ v ∈ S, |v| ≤ 1)
    (hfull : ∀ x v, |x| < 5 → v ∈ S → ∃ a b, (x,v,a,b) ∈ K) :
    MacroSupport (fun x v a b => (x,v,a,b) ∈ K) S F := by
  refine ⟨hs,hfull,?_,?_⟩
  · let m := fun p : MacroPoint => max |p.2.2.1| |p.2.2.2|
    have hc : Continuous m := by unfold m; fun_prop
    obtain ⟨M,hM⟩ := (hK.image hc).bddAbove
    refine ⟨M,?_⟩
    intro x v a b _ _ h
    exact max_le_iff.mp (hM (Set.mem_image_of_mem m h))
  · intro x y v w a b a' b' _ _ _ _ hne hp hq ht
    have he := D.support_identity hl hm hF hp hq (sub_ne_zero.mpr hne) ht
    exact ((div_eq_iff (sub_ne_zero.mpr hne)).mp he).trans (mul_comm _ _)

/-- When it is the selected matching, both positions are bounded by 9/2
and its absolute time is bounded by one. -/
def RichLabel (k : ℕ → J) (δ η : ℝ) : Prop :=
  ∀ᶠ n in atTop, |D.t n (k n)| ≤ 1 ∧ ∃ A : Finset I,
    A ⊆ D.window n ∧ δ*D.radius n ≤ (A.card:ℝ) ∧
    ∀ i ∈ A, ∃ j ∈ D.window n, D.E i j (k n) ∧ |(D.pt n i).1| ≤ 9/2 ∧
      |(D.pt n j).1| ≤ 9/2 ∧ η ≤ |PairSignal.gap (D.pt n i,D.pt n j)|

theorem safe_tube (hK : IsCompact K) (hl : D.LowerMass K) (hm : D.MeanApprox F)
    (hF : Continuous F) (hη : 0 < η) (hε : 0 < ε) :
    ∃ U : Set MacroPoint, IsOpen U ∧ K ⊆ U ∧ U ×ˢ U ⊆ PairSignal.safe F η ε := by
  have hsub : K ×ˢ K ⊆ PairSignal.safe F η ε := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    by_cases hg : |PairSignal.gap (p,q)| < η
    · exact .inr (.inr (.inl hg))
    have hne := abs_pos.mp (hη.trans_le (le_of_not_gt hg))
    refine .inr (.inr (.inr ⟨hne,?_⟩))
    rcases lt_or_ge 1 |PairSignal.time (p,q)| with ht | ht
    · exact .inl ht
    right
    have he := D.support_identity hl hm hF hp hq hne (ht.trans_lt (by norm_num))
    rwa [PairSignal.error,he,sub_self,abs_zero]
  obtain ⟨U,V,hU,hV,hu,hv,h⟩ :=
    generalized_tube_lemma hK hK (PairSignal.safe_open hF) hsub
  exact ⟨U ∩ V,hU.inter hV,fun _ hp => ⟨hu hp,hv hp⟩,fun _ hz => h ⟨hz.1.1,hz.2.2⟩⟩

/-- A positive-density matching cannot have every edge touching an
exceptional set of less than half the participant count. -/
theorem matching_hit (n : ℕ) (k : J) (U : Set MacroPoint) (A : Finset I)
    (hA : A ⊆ D.window n)
    (hsize : δ*D.radius n ≤ (A.card:ℝ))
    (hpartner : ∀ i ∈ A, ∃ j ∈ D.window n, D.E i j k ∧ |(D.pt n i).1| ≤ 9/2 ∧
      |(D.pt n j).1| ≤ 9/2 ∧ η ≤ |PairSignal.gap (D.pt n i,D.pt n j)|)
    (hsmall : ∀ B : Finset I, B ⊆ D.window n → (∀ i ∈ B, D.pt n i ∉ U) →
      (B.card:ℝ) < δ/2*D.radius n) :
    ∃ i j, D.pt n i ∈ U ∧ D.pt n j ∈ U ∧ D.E i j k ∧ |(D.pt n i).1| ≤ 9/2 ∧
      |(D.pt n j).1| ≤ 9/2 ∧ η ≤ |PairSignal.gap (D.pt n i,D.pt n j)| := by
  classical
  let P := fun i => D.pt n i ∈ U
  let A₀ := A.filter P
  let A₁ := A.filter (fun i => ¬P i)
  have hcount : (A₀.card:ℝ) + (A₁.card:ℝ) = (A.card:ℝ) := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast (Finset.card_filter_add_card_filter_not P)
  have h₁ : (A₁.card:ℝ) < δ/2*D.radius n :=
    hsmall A₁ (fun _ h => hA (Finset.mem_filter.mp h).1)
      (fun _ h => (Finset.mem_filter.mp h).2)
  have hsel : ∀ i : A₀, ∃ j ∈ D.window n, D.E i j k ∧ |(D.pt n i).1| ≤ 9/2 ∧
      |(D.pt n j).1| ≤ 9/2 ∧ η ≤ |PairSignal.gap (D.pt n i,D.pt n j)| :=
    fun i => hpartner i (Finset.mem_filter.mp i.property).1
  choose f hf he using hsel
  have hinj : Function.Injective f := by
    intro a b hab
    have h₀ := D.reverse _ _ _ (he a).1
    rw [hab] at h₀
    exact Subtype.ext (D.matching _ _ _ _ h₀ (D.reverse _ _ _ (he b).1))
  by_contra hno
  have hsub : A₀.attach.image f ⊆ D.window n := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact hf i
  have h₀ := hsmall _ hsub (by
    intro j hj hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact hno ⟨i,f i,(Finset.mem_filter.mp i.property).2,hu,he i⟩)
  rw [Finset.card_image_iff.mpr hinj.injOn,Finset.card_attach] at h₀
  linarith only [h₀,h₁,hsize,hcount]

theorem rich_error (hK : IsCompact K) (hl : D.LowerMass K) (hu : D.UpperMass K)
    (hm : D.MeanApprox F) (hF : Continuous F)
    (hδ : 0 < δ) (hη : 0 < η) (hr : D.RichLabel k δ η) (hε : 0 < ε) :
    ∀ᶠ n in atTop, |D.c n (k n)-F (D.t n (k n))| < ε := by
  obtain ⟨U,hU,hsub,hsafe⟩ := D.safe_tube hK hl hm hF hη hε
  filter_upwards [hr,hu U hU hsub (δ/2) (half_pos hδ)] with n hn hsmall
  obtain ⟨ht,A,hA,hsize,hpartner⟩ := hn
  obtain ⟨i,j,hi,hj,he,hx,hy,hgap⟩ := D.matching_hit n (k n) U A hA hsize hpartner hsmall
  obtain ⟨ht',hc'⟩ := D.signal n i j _ he (abs_pos.mp (hη.trans_le hgap))
  have hp := hsafe (show (D.pt n i,D.pt n j) ∈ U ×ˢ U from ⟨hi,hj⟩)
  have h₀ := PairSignal.safe_error hp hx hy hgap (by rwa [ht'])
  rwa [PairSignal.error,ht',hc'] at h₀

end PairCloud

end Lift30
