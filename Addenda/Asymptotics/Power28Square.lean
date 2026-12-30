module

public import Addenda.Asymptotics.Power28Centers

/-!
# Crossing estimate at one level of the packet size
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {ι : Type*} {P T : Finset ℂ} {I : Finset ι} {F : ι → Finset ℂ}
variable {B q t r : ℝ} {R J : ℕ}

def squareCost : ℕ := 2+4096*(18432+192*4096)

theorem family_charge (h : Family P I F) (m D : ι → ℕ)
    (hr : 2 ≤ R) (hJ : J ≤ R) (hn : R^16 ≤ P.card)
    (hq : ∀ v ∈ I, R^10 ≤ D v ∧ D v ≤ 1024*R^10)
    (hm : ∀ v ∈ I, m v ≤ 4*D v) (hf : ∀ v ∈ I, (F v).card ≤ m v)
    (hc : (∑ v ∈ I, m v*D v) ≤ 2*P.card^2) :
    R^2*(∑ v ∈ I, m v*(J*(F v).card)) ≤ squareCost*P.card^2 := by
  let A := I.filter fun v => R^7 ≤ (F v).card
  let E := I.filter fun v => ¬ R^7 ≤ (F v).card
  have ha : A ⊆ I := filter_subset _ _
  have he : E ⊆ I := filter_subset _ _
  have hp : 0 < R := by omega
  have hpart : (∑ v ∈ A, m v*(J*(F v).card)) + ∑ v ∈ E, m v*(J*(F v).card) =
      ∑ v ∈ I, m v*(J*(F v).card) := sum_filter_add_sum_filter_not _ _ _
  have hlow : R^2*(∑ v ∈ E, m v*(J*(F v).card)) ≤ 2*P.card^2 := by
    apply le_trans _ ((sum_le_sum_of_subset he).trans hc)
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have hv' : (F v).card ≤ R^7 := (lt_of_not_ge (mem_filter.mp hv).2).le
    calc
      R^2*(m v*(J*(F v).card)) ≤ R^2*(m v*(R*R^7)) := by gcongr
      _ = m v*R^10 := by ring
      _ ≤ m v*D v := Nat.mul_le_mul_left _ (hq v (he hv)).1
  have hm' (v) (hv : v ∈ A) : m v ≤ 4096*R^10 := by
    linarith only [hm v (ha hv),(hq v (ha hv)).2]
  have hr' : 2 ≤ R^7 := hr.trans (Nat.le_self_pow (by decide) _)
  have hh := (h.restrict ha).square hr'
    (fun v hv => (mem_filter.mp hv).2) (fun v hv => (hf v (ha hv)).trans (hm' v hv))
  have hs : R^6*(∑ v ∈ A, (F v).card^2) ≤ (18432+192*4096)*P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [hh, Nat.mul_le_mul_right (R*P.card) hn,
      Nat.mul_le_mul_right (P.card^2) (show 1 ≤ R from hp)]
  have hhigh : R^2*(∑ v ∈ A, m v*(J*(F v).card)) ≤
      4096*(R^6*(∑ v ∈ A, (F v).card^2)) := by
    rw [mul_sum,mul_sum,mul_sum]
    apply sum_le_sum
    intro v hv
    have hv' : R^7 ≤ (F v).card := (mem_filter.mp hv).2
    calc
      R^2*(m v*(J*(F v).card)) ≤ R^2*((4096*R^10)*(R*(F v).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (hm' v hv) (Nat.mul_le_mul_right _ hJ))
      _ = 4096*(R^6*(R^7*(F v).card)) := by ring
      _ ≤ 4096*(R^6*((F v).card*(F v).card)) := by gcongr
      _ = 4096*(R^6*(F v).card^2) := by rw [sq]
  rw [← hpart,mul_add]
  unfold squareCost
  linarith only [hhigh,hlow,hs]

theorem sum_cells (P T : Finset ℂ) (Z : ℂ → ℂ) (B q t : ℝ) (k : ℤ)
    (w : ℂ × ℤ → ℕ) :
    (∑ v ∈ cells P T Z B q t k, w v) =
      ∑ d ∈ T, ∑ i ∈ layers P (Z d) B q t k, w (d,i) := by
  let I := fun d => (layers P (Z d) B q t k).image fun i => (d,i)
  have hd : (T : Set ℂ).PairwiseDisjoint I := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,he⟩ := mem_image.mp hw
    exact hne (Prod.mk.inj he).1.symm
  unfold cells
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro d _
  rw [sum_image (fun i _ j _ h => (Prod.mk.inj h).2)]

end Directions.BandGap.Escape28.Power28

