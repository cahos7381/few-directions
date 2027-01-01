/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankCharts

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite groups of homotheties and their full orbits. -/

namespace ComplexGap

namespace Rank

variable {S : Finset Chart} {U A B : Finset ℂ} {c x u : ℂ}

def spin (c u x : ℂ) := c+u*(x-c)

def orbit (U : Finset ℂ) (c x : ℂ) := U.image (fun u => spin c u x)

def Stable (U : Finset ℂ) (c : ℂ) (A : Finset ℂ) :=
  ∀ u∈U, ∀ x∈A, spin c u x∈A

theorem spin_one (c x : ℂ) : spin c 1 x = x := by simp [spin]

theorem spin_center (u c : ℂ) : spin c u c=c := by simp [spin]

theorem spin_mul (c u v x : ℂ) : spin c (u*v) x = spin c u (spin c v x) := by
  simp [spin,mul_assoc]

theorem orbit_self (h : Rotations S U) (c x : ℂ) : x∈orbit U c x :=
  mem_image.mpr ⟨1,h.one,spin_one c x⟩

theorem orbit_card (U : Finset ℂ) (hx : x≠c) : (orbit U c x).card=U.card :=
  card_image_of_injective _ (fun _ _ h =>
    mul_right_cancel₀ (sub_ne_zero.mpr hx) (add_left_cancel h))

theorem stable_orbit (h : Rotations S U) (c x : ℂ) : Stable U c (orbit U c x) := by
  intro u hu y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨u*v,h.mul hu hv,spin_mul _ _ _ _⟩

theorem Stable.fwd (hc : Stable U c A) (h : Rotations S U) (hu : u∈U) :
    spin c u x ∈ A ↔ x∈A := by
  refine ⟨fun hx => ?_,hc _ hu _⟩
  have ht := hc _ (h.inverse hu) _ hx
  rwa [←spin_mul,inv_mul_cancel₀ (h.ne _ hu),spin_one] at ht

theorem Stable.union (ha : Stable U c A) (hb : Stable U c B) : Stable U c (A∪B) := by
  intro u hu x hx
  rcases mem_union.mp hx with h|h
  · exact mem_union_left _ (ha _ hu _ h)
  exact mem_union_right _ (hb _ hu _ h)

theorem Stable.diff (ha : Stable U c A) (h : Rotations S U) (hb : Stable U c B) :
    Stable U c (A \ B) := by
  intro u hu x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨ha _ hu _ hx,fun he => hn ((hb.fwd h hu).mp he)⟩

theorem Stable.center (U : Finset ℂ) (c : ℂ) : Stable U c {c} := by
  intro u _ x hx
  rw [mem_singleton] at hx ⊢
  rw [hx,spin_center]

theorem Stable.orbit_subset (ha : Stable U c A) (hx : x∈A) : orbit U c x ⊆ A := by
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact ha _ hv _ hx

theorem Stable.dvd (h : Rotations S U) (ha : Stable U c A) (hc : c∉A) :
    U.card ∣ A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hn : A.Nonempty
    · obtain ⟨x,hx⟩ := hn
      have hs := ha.orbit_subset hx
      have hv := ih _ (sdiff_ssubset hs ⟨x,orbit_self h c x⟩)
        (ha.diff h (stable_orbit h c x)) (fun he => hc (mem_sdiff.mp he).1)
      rw [←card_sdiff_add_card_eq_card hs]
      exact Nat.dvd_add hv (dvd_of_eq (orbit_card U (show x≠c from fun he => hc (he ▸ hx))).symm)
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact dvd_zero _

theorem Stable.period (ha : Stable U c A) (h : Rotations S U) (hc : c∈A) :
    U.card ∣ A.card-1 := by
  have hv := Stable.dvd h (ha.diff h (Stable.center U c)) (by simp)
  have hs : ({c} : Finset ℂ) ⊆ A := singleton_subset_iff.mpr hc
  rwa [card_sdiff_of_subset hs,card_singleton] at hv

theorem full_orbits (h : Rotations S U) (c : ℂ) (j : ℕ) :
    ∃ A : Finset ℂ, c∈A ∧ Stable U c A ∧ A.card=1+U.card*j := by
  induction j with
  | zero => exact ⟨{c},by simp,Stable.center _ _,by simp⟩
  | succ j ih =>
    obtain ⟨A,hc,ha,hu⟩ := ih
    obtain ⟨x,hx⟩ := _root_.Infinite.exists_notMem_finset A
    have hne : x≠c := fun he => hx (he ▸ hc)
    have hd : Disjoint A (orbit U c x) := by
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy'
      exact hx ((ha.fwd h hv).mp hy)
    refine ⟨A ∪ orbit U c x,mem_union_left _ hc,ha.union (stable_orbit h c x),?_⟩
    rw [card_union_of_disjoint hd,hu,orbit_card U hne]
    ring

theorem stable_of_near (h : Rotations S U) (hc : CommonCenter S c)
    (he : ∀ z∈S, Near A 0 (act z)) : Stable U c A := by
  intro u hu
  have hz := (h.mem u).mp hu
  clear hu
  induction hz using Submonoid.closure_induction with
  | one => simp [spin_one]
  | mem v hv =>
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    intro x hx
    change c + z.1*(x-c) ∈ A
    rw [←center_action hc hz]
    by_contra ht
    have hv := card_pos.mpr (show (A.image (act z) \ A).Nonempty from
      ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem _ hx,ht⟩⟩)
    exact hv.not_ge (he z hz).2
  | mul a b _ _ ha hb =>
    intro x hx
    rw [spin_mul]
    exact ha _ (hb _ hx)

theorem stable_map (ha : Stable U c A) (h : Rotations S U) (hc : CommonCenter S c)
    {z : Chart} (hz : z∈S) (hx : x∈A) : act z x ∈ A := by
  rw [center_action hc hz]
  exact ha _ (h.gen hz) _ hx

theorem finite_upper (h : Rotations S U) (hc : CommonCenter S c) (k : ℕ) (hk : 2≤k) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧ (outputs S A).card ≤ k + 1 + U.card + S.card*2 := by
  let j := k/U.card+1
  have hp := card_pos.mpr (show U.Nonempty from ⟨1,h.one⟩)
  obtain ⟨X,_,hx,hu⟩ := full_orbits h c j
  have hl : k ≤ X.card := by
    rw [hu]
    exact le_trans (Nat.lt_mul_div_succ k hp).le (by unfold j;omega)
  obtain ⟨A,h₀,h₁,hA,ha⟩ := outputs_cut hk hl
    (fun z hz _ hy => stable_map hx h hc hz hy)
  refine ⟨A,h₀,h₁,hA,ha.trans ?_⟩
  rw [hu]
  unfold j
  rw [mul_add,mul_one]
  have ht := Nat.mul_div_le k U.card
  omega

end Rank

end ComplexGap

end Directions.Critical
