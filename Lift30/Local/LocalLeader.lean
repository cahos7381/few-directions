/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalBranch

/-!
# Measurable representatives of the active physical times

Only the projective frame uses representatives. Each active integer label
still carries its own direction, including the labels in a simultaneous run.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.Projective

open Rank

def leader (p : Profile) (i : ℤ) :=
  active p i ∧ ∀ j, active p j → p.T j = p.T i → i ≤ j

variable {p p' : Profile} {i j s : ℤ}

theorem leader_ne (hi : leader p i) (hj : leader p j) (he : i ≠ j) : p.T i ≠ p.T j :=
  fun h => he (le_antisymm (hi.2 _ hj.1 h.symm) (hj.2 _ hi.1 h))

theorem leader_eq (he : active p' = active p) (ht : p'.T = p.T) : leader p' = leader p := by
  funext i
  simp only [leader,he,ht]

theorem Shifted.leaders (h : Shifted p p' s) : ∀ j, leader p' j ↔ leader p (s+j) := by
  intro j
  simp only [leader,h.labels,h.clock,sub_left_inj]
  apply and_congr_right
  intro _
  constructor
  · intro hl k hk he
    have hu := hl (k-s) (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
    omega
  intro hl k hk he
  exact le_of_add_le_add_left (hl _ hk he)

theorem Valid.first (h : Valid p) (hi : active p i) :
    ∃ j, leader p j ∧ p.T j = p.T i := by
  let A := {j | active p j ∧ p.T j = p.T i}
  have ha : A.Finite := (h.input.calendar_finite (p.T i)).subset fun _ h => h.2
  obtain ⟨j,hj,hmin⟩ := Set.Finite.exists_minimalFor id A ha ⟨i,hi,rfl⟩
  refine ⟨j,⟨hj.1,?_⟩,hj.2⟩
  intro k hk he
  rcases le_total j k with hh|hh
  · exact hh
  exact hmin (show k ∈ A from ⟨hk,he.trans hj.2⟩) hh

theorem Valid.leaders (h : Valid p) : ∃ z, eligible (leader p) z := by
  have h₀ : (0:ℤ) ≠ 1 := by decide
  obtain ⟨m,h₁,h₂,hd⟩ := (h.input.third h₀).exists
  obtain ⟨r,hr,hr'⟩ := h.first (active_hit p h₀)
  obtain ⟨s,hs,hs'⟩ := h.first (active_hit p h₁)
  obtain ⟨t,ht,ht'⟩ := h.first (active_hit p h₂)
  have ha : p.T r ≠ p.T s := by
    rw [hr',hs',← h.input.sec h₀,← h.input.sec h₁]
    exact h.input.different hd
  have hb : p.T r ≠ p.T t := by
    rw [hr',ht',← h.input.sec h₀,← h.input.sec h₂,Tail.sec_reverse p.V p.U 0 1]
    apply h.input.different
    rw [Tail.det_swap,Tail.det_cycle]
    exact neg_ne_zero.mpr hd
  have hc : p.T s ≠ p.T t := by
    rw [hs',ht',← h.input.sec h₁,← h.input.sec h₂]
    exact h.input.different_at hd
  exact ⟨(r,s,t),hr,hs,ht,ne_of_apply_ne _ ha,ne_of_apply_ne _ hb,ne_of_apply_ne _ hc⟩

theorem three {z : Tag} (hz : eligible (leader p) z) :
    p.T z.1 ≠ p.T z.2.1 ∧ p.T z.1 ≠ p.T z.2.2 ∧ p.T z.2.1 ≠ p.T z.2.2 :=
  ⟨leader_ne hz.1 hz.2.1 hz.2.2.2.1,leader_ne hz.1 hz.2.2.1 hz.2.2.2.2.1,
    leader_ne hz.2.1 hz.2.2.1 hz.2.2.2.2.2⟩

theorem leader_set {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Profile}
    (h : Source μ P) (j : ℤ) : MeasurableSet {ω | leader (P ω) j} := by
  have ht (i : ℤ) : Measurable (fun ω => (P ω).T i) := h.ratios.clock i
  simp only [leader,Set.ofPred_and]
  apply (active_set h j).inter
  exact Tail.all_set fun i =>
    (active_set h i).imp ((measurableSet_eq_fun (ht i) (ht j)).imp (MeasurableSet.const _))

end Directions.BandGap.Lift.Projective
