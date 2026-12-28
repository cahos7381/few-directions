module

public import Directions.NearMinimum.OverChord

/-!
# All large direction counts with up to (n−2)/2 interior points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {A : Finset ℂ} {C n k m : ℕ}

theorem Moving.insert_many (hu : Phase.UnitSet A) (ha : 3 ≤ A.card)
    (hk : 2*k+1 ≤ A.card) :
    Cardinal.mk (multiClasses (A.card+1) k ((lines A).card+A.card)) = 𝔠 := by
  obtain ⟨B,t,u,a,hc,hl,hs⟩ := Moving.oriented ha hu hk
  have hb : 3 ≤ B.card := by omega
  rw [←hc,←hl]
  rcases hs.eq_or_lt with he|he
  · rw [he];exact a.many hb
  obtain ⟨p,hp⟩ := a.ranked hb he
  exact hp.many

theorem Moving.high_endpoint (hn : 4 ≤ n) (hk : 2*k+2 ≤ n)
    (hl : 2*n ≤ m+2) (hu : m ≤ n.choose 2) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.choose_succ_succ,Nat.choose_one_right] at hu
  change m ≤ a + a.choose 2 at hu
  obtain ⟨B,hB,hU,hm⟩ := circle_range (a := a) (k := m-a) (by omega) (by omega) (by omega)
  have ht := insert_many (k := k) hU (by omega) (by omega)
  rwa [hB,hm,Nat.sub_add_cancel (by omega)] at ht

def endpointTest (n k m : ℕ) :=
  if m+4 ≤ 2*n then bottomTest n k m
  else if m+3 = 2*n then threeTest n k else m ≤ n.choose 2

def endpointCard (n k m : ℕ) : Cardinal :=
  if m+4 ≤ 2*n then bottomCard n k m
  else if m+3 = 2*n then (if threeTest n k then 𝔠 else 0)
  else if m ≤ n.choose 2 then 𝔠 else 0

theorem endpoint_spectrum (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (hk : 2*k+2 ≤ n) :
    Attains n k m ↔ endpointTest n k m := by
  unfold endpointTest
  split
  next hm => exact bottom_iff hc hn hi ha hm
  split
  next hm => rw [show m = 2*n-3 by omega];exact three_iff hc hn hi ha
  constructor
  · rintro ⟨P,rfl,_,_,rfl⟩;exact lines_le_choose P
  intro hu
  exact Moving.multi_some (Moving.high_endpoint (by omega) hk (by omega) hu)

theorem endpoint_count (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hi : 2 ≤ k) (ha : n ≤ C*(n-k)) (hk : 2*k+2 ≤ n) :
    Cardinal.mk (multiClasses n k m) = endpointCard n k m := by
  unfold endpointCard
  split
  next hm => exact bottom_card hc hn hi ha hm
  split
  next hm => rw [show m = 2*n-3 by omega];exact three_count hc hn hi ha
  split
  next hu => exact Moving.high_endpoint (by omega) hk (by omega) hu
  next hu => rw [multi_empty k (by omega : n.choose 2 < m)];exact mk_eq_zero _

theorem direction_endpoint (hn : 10^15 ≤ n) (hi : 2 ≤ k) (ha : 2*k+2 ≤ n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    (m+6 = 2*n ∧ Twin.Allowed n k) ∨ (m+4 = 2*n ∧ boundaryTest n k) ∨
    (m+3 = 2*n ∧ (2*k+3 ≤ n ∨ Even n ∧ Even k)) ∨ (2*n ≤ m+2 ∧ m ≤ n.choose 2) := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  change Attains n k m ↔ _
  rw [endpoint_spectrum (by decide) (seven_two.trans hn) hi (by omega) ha,endpointTest]
  unfold bottomTest threeTest
  split
  next h =>
    rw [show m+3 = 2*n ↔ False by exact iff_false_intro (by omega),show 2*n ≤ m+2 ↔ False by exact iff_false_intro (by omega)]
    simp
  next h =>
    rw [show m+6 = 2*n ↔ False by exact iff_false_intro (by omega),show m+4 = 2*n ↔ False by exact iff_false_intro (by omega)]
    split
    next h' => rw [show 2*n ≤ m+2 ↔ False by exact iff_false_intro (by omega)];simp [h']
    next h' => rw [show 2*n ≤ m+2 ↔ True by exact iff_true_intro (by omega)];simp [h']

end Directions
