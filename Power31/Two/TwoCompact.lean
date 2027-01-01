/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoRare

/-!
# A compact set of genuine mixed origins
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
open Projection (spot)


open Shelves
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {D L k C j : ℕ}

def Starts (z : ℤ) (x : State B) :=
  ¬(system B).Three x ∧ (system B).Swap x 0 0 z

structure Core (z : ℤ) (x : State B) : Prop where
  deep : Deep x
  valid : Valid x.1
  typical : Typical x
  single : (system B).Single x
  starts : Starts z x

theorem two_shift (x : State B) (hn : ¬(system B).Three x) (t a : ℤ) :
    ¬(system B).Three ((system B).root x t a) := by
  let F := system B
  rintro ⟨i,j,k,h₁,h₂,h₃⟩
  obtain ⟨i',hi⟩ := (F.bij x t).2 (i+a)
  obtain ⟨j',hj⟩ := (F.bij x t).2 (j+a)
  obtain ⟨k',hk⟩ := (F.bij x t).2 (k+a)
  have h₄ := F.speed_root x t a i'
  have h₅ := F.speed_root x t a j'
  have h₆ := F.speed_root x t a k'
  rw [hi,add_sub_cancel_right] at h₄
  rw [hj,add_sub_cancel_right] at h₅
  rw [hk,add_sub_cancel_right] at h₆
  apply hn
  exact ⟨i',j',k',fun h => h₁ (h₄.trans (h.trans h₅.symm)),
    fun h => h₂ (h₄.trans (h.trans h₆.symm)),fun h => h₃ (h₅.trans (h.trans h₆.symm))⟩

theorem shift_to_origin (ht : Typical x) (hn : ¬(system B).Three x) (ho : ¬OneSpeed x) :
    ∃ t a z : ℤ, Starts z ((system B).root x t a) := by
  unfold OneSpeed at ho
  push Not at ho
  obtain ⟨i,k,hk⟩ := ho
  let F := system B
  let t := F.contact x i k
  let a := F.rank x t i
  refine ⟨t,a,F.rank x t k-a,two_shift x hn t a,?_⟩
  have he := (F.swap_root x t a 0 i k).mpr (by rw [add_zero];exact ht.moves.contacts hk)
  rw [show F.rank x t i-a=0 from sub_self _] at he
  exact he

theorem Weak.positive_origin (e : Weak h φ ν)
    (hp : ∃ᵐ x ∂(ν : Measure (State B)), ¬(system B).Three x ∧ ¬OneSpeed x) :
    ∃ z : ℤ, ∃ᵐ x ∂(ν : Measure (State B)), Starts z x := by
  by_contra! hh
  have ha : ∀ᵐ x ∂(ν : Measure (State B)), ∀ t a z : ℤ,
      ¬Starts z ((system B).root x t a) := by
    apply ae_all_iff.mpr
    intro t
    apply ae_all_iff.mpr
    intro a
    exact (e.stationary.root t a).quasiMeasurePreserving.ae (ae_all_iff.mpr hh)
  obtain ⟨x,⟨hn,ho⟩,ht,hx⟩ := (hp.and_eventually (e.typical.and ha)).exists
  obtain ⟨t,a,z,hh⟩ := shift_to_origin ht hn ho
  exact hx t a z hh

theorem Weak.compact_origin (e : Weak h φ ν)
    (hp : ∃ᵐ x ∂(ν : Measure (State B)), ¬(system B).Three x ∧ ¬OneSpeed x) :
    ∃ (z : ℤ) (K : Set (State B)), IsCompact K ∧
      0 < (ν : Measure (State B)) K ∧ ∀ x ∈ K, Core z x := by
  obtain ⟨z,hz⟩ := e.positive_origin hp
  let μ := (ν : Measure (State B))
  let R := fun x : State B => Deep x ∧ Valid x.1 ∧ Typical x ∧ (system B).Single x
  have hr : ∀ᵐ x ∂μ, R x := e.deep.and (e.valid.and (e.typical.and e.single))
  obtain ⟨A,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hr)
  let G := {x : State B | Starts z x} \ A
  have hg : MeasurableSet G :=
    (e.stationary.measurable_three.compl.inter (e.stationary.measurable_swap 0 0 z)).diff hm
  have hn : 0 < μ G := by
    by_contra! hno
    have h₁ : ∀ᵐ x ∂μ, x ∉ G := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using nonpos_iff_eq_zero.mp hno
    have h₂ : ∀ᵐ x ∂μ, x ∉ A := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h₀
    obtain ⟨x,hx,hg,ha⟩ := (hz.and_eventually (h₁.and h₂)).exists
    exact hg ⟨hx,ha⟩
  obtain ⟨K,hk,hc,hK⟩ := hg.exists_lt_isCompact_of_ne_top (measure_ne_top μ _) hn
  refine ⟨z,K,hc,hK,?_⟩
  intro x hx
  obtain ⟨hx,ha⟩ := hk hx
  obtain ⟨hd,hv,ht,hs⟩ := not_not.mp (fun hh : ¬R x => ha (hs hh))
  exact ⟨hd,hv,ht,hs,hx⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
