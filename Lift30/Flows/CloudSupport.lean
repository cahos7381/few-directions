module

public import Lift30.Flows.PairSignal

/-! # Reading the exact support identity from a truncated time average

A single particle in the first neighborhood must use different matching
labels to meet all particles in the second neighborhood. Thus a failure
of the support identity gives linearly many bad labels.
-/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology

/-- A sequence of measured spatial windows, with the same labelled graph
and possibly different reference points and tangent gauges. -/
structure PairCloud (I J : Type*) where
  radius : ℕ → ℝ
  pt : ℕ → I → MacroPoint
  t : ℕ → J → ℝ
  c : ℕ → J → ℝ
  E : I → I → J → Prop
  window : ℕ → Finset I
  pos : ∀ n, 0 < radius n
  complete : ∀ i j, i ≠ j → ∃ k, E i j k
  reverse : ∀ i j k, E i j k → E j i k
  matching : ∀ i j l k, E i j k → E i l k → j = l
  signal : ∀ n i j k, E i j k → PairSignal.gap (pt n i,pt n j) ≠ 0 →
    PairSignal.time (pt n i,pt n j) = t n k ∧
    PairSignal.value (pt n i,pt n j) = c n k

variable {I J : Type*} {K : Set MacroPoint} {S : Set ℝ} {F : ℝ → ℝ}

namespace PairCloud

/-- The signal condition follows from the two exact incidence equations. -/
theorem signal_of_tangent {x v A B : I → ℝ} {t d : J → ℝ} {E : I → I → J → Prop}
    (he : ∀ i j k, E i j k → x i-x j = t k*(v i-v j)) (hd : Tangent v t E A B d)
    (i j : I) (k : J) (h : E i j k)
    (hg : PairSignal.gap ((x i,v i,A i,B i),(x j,v j,A j,B j)) ≠ 0) :
    PairSignal.time ((x i,v i,A i,B i),(x j,v j,A j,B j)) = t k ∧
    PairSignal.value ((x i,v i,A i,B i),(x j,v j,A j,B j)) = d k := by
  have ht : PairSignal.time ((x i,v i,A i,B i),(x j,v j,A j,B j)) = t k :=
    (div_eq_iff hg).mpr (he i j k h)
  refine ⟨ht,?_⟩
  rw [PairSignal.value,ht]
  apply (div_eq_iff hg).mpr
  exact (hd i j k h).trans (mul_comm _ _)

variable (D : PairCloud I J)

/-- The neighborhood lower bound from the empirical limit. -/
def LowerMass (K : Set MacroPoint) : Prop :=
  ∀ p ∈ K, ∀ U ∈ 𝓝 p, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    ∃ B : Finset I, δ*D.radius n ≤ (B.card:ℝ) ∧ ∀ i ∈ B, D.pt n i ∈ U

/-- The truncated time average is uniform over subsets of active labels.
The time interval lies strictly inside the averaging interval [-2,2]. -/
def MeanApprox (F : ℝ → ℝ) : Prop :=
  ∀ N : ℝ, 0 < N → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    ∀ B : Finset J, (∀ k ∈ B, |D.t n k| < 3/2 ∧ |D.c n k| ≤ N) →
      (∑ k ∈ B, |D.c n k-F (D.t n k)|) < δ*D.radius n

/-- For every neighborhood of the limiting compact support, only o(R)
members of the observed finite particle window are outside it. -/
def UpperMass (K : Set MacroPoint) : Prop :=
  ∀ U : Set MacroPoint, IsOpen U → K ⊆ U → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    ∀ B : Finset I, B ⊆ D.window n → (∀ i ∈ B, D.pt n i ∉ U) →
      (B.card:ℝ) < δ*D.radius n

/-- Finite consequence of a violated support identity. -/
theorem many_bad (n : ℕ) (i : I) (B : Finset I) {ε N : ℝ}
    (hbad : ∀ j ∈ B,
      PairSignal.gap (D.pt n i,D.pt n j) ≠ 0 ∧
      |PairSignal.time (D.pt n i,D.pt n j)| < 3/2 ∧
      |PairSignal.value (D.pt n i,D.pt n j)| ≤ N ∧
      ε ≤ PairSignal.error F (D.pt n i,D.pt n j)) :
    ∃ L : Finset J, L.card = B.card ∧
      (∀ k ∈ L, |D.t n k| < 3/2 ∧ |D.c n k| ≤ N) ∧
      (B.card:ℝ)*ε ≤ ∑ k ∈ L, |D.c n k-F (D.t n k)| := by
  classical
  have hall : ∀ j : B, ∃ k, D.E i j k := by
    intro j
    apply D.complete
    intro h
    have h₀ := (hbad j j.property).1
    simp [h,PairSignal.gap] at h₀
  choose f he using hall
  have hinj : Function.Injective f := by
    intro j l h
    exact Subtype.ext (D.matching i j l (f j) (he j) (by rw [h]; exact he l))
  let L := B.attach.image f
  have hcard : L.card = B.card := by
    unfold L
    rw [Finset.card_image_iff.mpr hinj.injOn,Finset.card_attach]
  have hgood : ∀ k ∈ L,
      (|D.t n k| < 3/2 ∧ |D.c n k| ≤ N) ∧ ε ≤ |D.c n k-F (D.t n k)| := by
    intro k hk
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hg,h₁,h₂,h₃⟩ := hbad j j.property
    obtain ⟨ht,hc⟩ := D.signal n i j _ (he j) hg
    unfold PairSignal.error at h₃
    rw [ht] at h₁
    rw [hc] at h₂
    rw [ht,hc] at h₃
    exact ⟨⟨h₁,h₂⟩,h₃⟩
  refine ⟨L,hcard,fun k hk => (hgood k hk).1,?_⟩
  have hb := Finset.sum_le_sum (s:=L) (f:=fun _ => ε)
    (g:=fun k => |D.c n k-F (D.t n k)|) (fun k hk => (hgood k hk).2)
  rwa [Finset.sum_const,nsmul_eq_mul,hcard] at hb

theorem support_identity (hl : D.LowerMass K) (hm : D.MeanApprox F)
    (hF : Continuous F) {p q : MacroPoint} (hp : p ∈ K) (hq : q ∈ K)
    (hg : PairSignal.gap (p,q) ≠ 0) (ht : |PairSignal.time (p,q)| < 3/2) :
    PairSignal.value (p,q) = F (PairSignal.time (p,q)) := by
  by_contra hbad
  obtain ⟨ε,N,hε,hN,U,hU,V,hV,hUV⟩ := PairSignal.bad_neighborhood hF hg ht hbad
  obtain ⟨α,hα,hleft⟩ := hl p hp U hU
  obtain ⟨δ,hδ,hright⟩ := hl q hq V hV
  obtain ⟨n,⟨A,hA,hA'⟩,⟨B,hB,hB'⟩,hn⟩ :=
    (hleft.and (hright.and (hm N hN (ε*δ) (mul_pos hε hδ)))).exists
  have hne : A.Nonempty := Finset.card_pos.mp
    (Nat.cast_pos.mp ((mul_pos hα (D.pos n)).trans_le hA))
  obtain ⟨i,hi⟩ := hne
  obtain ⟨L,_,hL,hL'⟩ := D.many_bad n i B
    (fun j hj => hUV _ (hA' i hi) _ (hB' j hj))
  have hmul := mul_le_mul_of_nonneg_right hB hε.le
  linarith only [hL',hn L hL,hmul]

end PairCloud

end Lift30
