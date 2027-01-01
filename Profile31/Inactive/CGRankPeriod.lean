/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankGeometry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The exact zero-excess sizes for templates of rank zero. -/

namespace ComplexGap

namespace Rank

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U A : Finset ℂ} {c : ℂ}
  {d k : ℕ}

theorem center_mem (he : External T) (hp : Anchor T p)
    (hc : CommonCenter (family T p) c) (ht : 1<T.card)
    (ha : 2≤A.card) (hz : excess A T=0) : c∈A := by
  have hpm : p∈T := hp.2.resolve_right (by intro h;simp [h] at ht)
  obtain ⟨z,hzu,hn⟩ := exists_mem_ne ht p
  let D := (directions (scene A T)).erase none
  have hs : A.image (label p) ⊆ D := by
    intro t h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hv := transversal_mem hp.1 hpm hp.1 hx
    simpa only [act,chart,div_self hp.1,one_mul,mul_one,sub_self,add_zero] using hv
  have hi := label_injective hp.1
  have hd : A.image (label p) = D := by
    apply eq_of_subset_of_card_le hs
    unfold D
    rw [card_image_of_injective _ hi,card_erase_of_mem (horizontal_mem T ha)]
    unfold excess at hz
    omega
  have hm : label p c ∈ D := by
    apply mem_erase.mpr
    refine ⟨by simp [label],mem_image.mpr ⟨(z,p),mem_offDiag.mpr
      ⟨mem_union_right _ hzu,mem_union_right _ hpm,hn⟩,?_⟩⟩
    exact internal_slope he hp hc hzu hpm hn
  rw [←hd] at hm
  obtain ⟨x,hx,hu⟩ := mem_image.mp hm
  exact (hi hu) ▸ hx

theorem rotations_trivial (hp : Anchor T p) (h : Rotations (family T p) U)
    (ht : T.card≤1) : U.card=1 := by
  have hs : ∀ g∈family T p, g.1=1 := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    have hpm := hp.2.resolve_right (fun he => by simp [he] at hz)
    have he : z=p := by
      by_contra hn
      exact ht.not_gt (one_lt_card.mpr ⟨z,hz,p,hpm,hn⟩)
    change p.2/z.2=1
    rw [he,div_self hp.1]
  have hu : ∀ u∈U, u=1 := by
    intro u hh
    have hm := (h.mem _).mp hh
    clear hh
    induction hm using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
      exact hs g hg
    | one => rfl
    | mul a b _ _ ha hb => simp [ha,hb]
  exact card_eq_one.mpr ⟨1,Subset.antisymm
    (fun _ hx => mem_singleton.mpr (hu _ hx)) (singleton_subset_iff.mpr h.one)⟩

theorem zero_iff (he : External T) (hp : Anchor T p)
    (hc : CommonCenter (family T p) c) (h : Rotations (family T p) U)
    (ha : 2≤A.card) :
    excess A T=0 ↔ Stable U c A ∧ (c∈A ∨ T.card≤1) := by
  constructor
  · intro hz
    have hn := near_all he hp ha
    rw [hz] at hn
    refine ⟨stable_of_near h hc hn,?_⟩
    by_cases ht : 1<T.card
    · exact Or.inl (center_mem he hp hc ht ha hz)
    exact Or.inr (le_of_not_gt ht)
  exact fun hA => center_zero he hp hc h hA.1 hA.2

theorem zero_dvd (he : External T) (hp : Anchor T p)
    (hc : CommonCenter (family T p) c) (h : Rotations (family T p) U)
    (ha : 2≤A.card) (hz : excess A T=0) :
    U.card ∣ A.card-1 := by
  obtain ⟨hs,hc'|ht⟩ := (zero_iff he hp hc h ha).mp hz
  · exact hs.period h hc'
  rw [rotations_trivial hp h ht]
  exact one_dvd _

theorem exact_period (he : External T) (hp : Anchor T p)
    (hc : CommonCenter (family T p) c) (h : Rotations (family T p) U)
    (hk : 2≤k) :
    (∃ A : Finset ℂ, A.card=k ∧ excess A T=0) ↔ U.card ∣ k-1 := by
  constructor
  · rintro ⟨A,rfl,hz⟩
    exact zero_dvd he hp hc h hk hz
  rintro ⟨j,hj⟩
  obtain ⟨A,hm,ha,hk'⟩ := full_orbits h c j
  exact ⟨A,by omega,center_zero he hp hc h ha (Or.inl hm)⟩

structure FiniteLaw (T : Finset Point) : Prop where
  bounded : ∃ C : ℕ, ∀ k : ℕ, 2≤k →
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧ excess A T ≤ C
  period : ∃ m : ℕ, 0<m ∧ ∀ k : ℕ, 2≤k →
    ((∃ A : Finset ℂ, A.card=k ∧ excess A T=0) ↔ m ∣ k-1)

theorem to_finite (he : External T) (hp : Anchor T p)
    (hz : FiniteCase (family T p)) : FiniteLaw T := by
  obtain ⟨ht,c,hc⟩ := hz
  obtain ⟨U,h⟩ := exists_rotations ht
  have hm := card_pos.mpr (show U.Nonempty from ⟨1,h.one⟩)
  refine ⟨⟨1+U.card+(family T p).card*2+T.card^2,?_⟩,
    ⟨U.card,hm,fun _ hk => exact_period he hp hc h hk⟩⟩
  intro k hk
  obtain ⟨A,h₀,h₁,hA,hB⟩ := finite_upper h hc k hk
  have hu := excess_le he hp A
  exact ⟨A,h₀,h₁,hA,by omega⟩

end Rank

end ComplexGap

end Directions.Critical
