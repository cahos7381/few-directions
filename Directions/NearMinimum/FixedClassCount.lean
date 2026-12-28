module

public import Directions.NearMinimum.OddMultiCount
public import Directions.NearMinimum.ClassSpectrum

/-!
# Cardinalities for every positive prescribed number of interior points

Finite numbers are given by natural-number formulas. Above the last
finite level the cardinality jumps to the continuum in one step
(or two steps in the presence of a gap).
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Cardinal

variable {n k m : ℕ}

theorem single_classes (n m : ℕ) : multiClasses n 1 m = shapes n m := by
  ext A
  constructor
  · rintro ⟨P,hg,hc,hk,hd,rfl⟩
    obtain ⟨p,he⟩ := card_eq_one.mp hk
    have hp := mem_inner.mp (show p ∈ innerPoints P by simp [he])
    refine ⟨P,p,hc,hg,(single_iff_unique hg).mpr ⟨hp.1,hp.2,?_⟩,hd,rfl⟩
    intro x hx hi
    exact mem_singleton.mp (he ▸ mem_inner.mpr ⟨hx,hi⟩ : x ∈ ({p} : Finset ℂ))
  rintro ⟨P,p,hc,hg,hi,hd,rfl⟩
  obtain ⟨hp,hp',hu⟩ := (single_iff_unique hg).mp hi
  refine ⟨P,hg,hc,card_eq_one.mpr ⟨p,?_⟩,hd,rfl⟩
  ext x
  rw [mem_inner,mem_singleton]
  exact ⟨fun h => hu x h.1 h.2, by rintro rfl;exact ⟨hp,hp'⟩⟩

theorem multi_empty (k : ℕ) (hu : n.choose 2 < m) : multiClasses n k m = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨P,_,rfl,_,rfl,_⟩
  exact hu.not_ge (lines_le_choose _)

theorem finite_mk {S : Set (Set (Finset ℂ))} {d : ℕ} (hf : S.Finite) (hc : S.ncard = d) :
    Cardinal.mk S = d := by
  exact mk_set_eq_nat_iff_finset.mpr ⟨hf.toFinset,hf.coe_toFinset,
    by rw [←Set.ncard_coe_finset,hf.coe_toFinset,hc]⟩

def fourCard (n k : ℕ) : Cardinal :=
  if Even n then (if Even k then 𝔠 else 2) else (oddMultiCount n k : Cardinal)

theorem multi_four_card (hn : 10^15 ≤ n) (hi : 2 ≤ k) (hk : 4*k+37 < n) :
    Cardinal.mk (multiClasses n k (2*n-4)) = fourCard n k := by
  unfold fourCard
  split
  next he =>
    split
    next hoe => exact Moving.even_four_many (by omega) he (by omega) hoe
    next hoe =>
      have ho := Nat.not_even_iff_odd.mp hoe
      have hf : (multiClasses n k (2*n-4)).Finite := by
        rw [even_odd_classes hn he hi ho hk]
        exact (Set.finite_singleton _).insert _
      simpa using finite_mk hf (even_odd_count hn he hi ho hk)
  next he =>
    obtain ⟨hf,hc⟩ := odd_multi_count hn (Nat.not_even_iff_odd.mp he) hi hk
    exact finite_mk hf hc

theorem multi_low_card (hn : 10^15 ≤ n) (hi : 2 ≤ k) (hk : 4*k+37 < n)
    (hm : m+5 ≤ 2*n) :
    Cardinal.mk (multiClasses n k m) = if m+6 = 2*n ∧ Even n ∧ 4 ∣ k then 1 else 0 := by
  rw [multiple_classes (by decide : 0 < 2) (seven_two.trans hn) hi (by omega) hm]
  simp only [Twin.Allowed,and_iff_right (by omega : k+4 < n),show n ≠ 2*k+6 by omega,
    false_implies,and_true]
  split
  · simp
  exact mk_eq_zero _

def fixedCard (n k m : ℕ) : Cardinal :=
  if k = 1 then
    if m+4 ≤ 2*n then (classCount n m : Cardinal)
    else if m ≤ n.choose 2 then 𝔠 else 0
  else if m+5 ≤ 2*n then
    if m+6 = 2*n ∧ Even n ∧ 4 ∣ k then 1 else 0
  else if m+4 = 2*n then fourCard n k
  else if m ≤ n.choose 2 then 𝔠 else 0

theorem fixed_cardinal (hn : 10^15 ≤ n) (hi : 1 ≤ k) (hk : 4*k+37 < n) :
    Cardinal.mk (multiClasses n k m) = fixedCard n k m := by
  unfold fixedCard
  split
  next he =>
    rw [he,single_classes]
    exact class_cardinal (by omega)
  split
  next hm => exact multi_low_card hn (by omega) hk hm
  split
  next hm =>
    rw [show m = 2*n-4 by omega]
    exact multi_four_card hn (by omega) hk
  split
  next hu => exact multiClasses_cardinal_high (by omega) (by omega) hu (Or.inl (by omega))
  next hu => rw [multi_empty k (by omega : n.choose 2 < m)];exact mk_eq_zero _

theorem direction_class_count_fixed (hn : 10^15 ≤ n) (hi : 1 ≤ k) (hk : 4*k+37 < n) (m : ℕ) :
    Cardinal.mk {A : Set (Finset ℂ) | ∃ P : Finset ℂ,
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      P.card = n ∧ {x | x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))}.ncard = k ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m ∧
      A = {Q | ∃ F : ℂ ≃ᵃ[ℝ] ℂ, P.image F = Q}} = fixedCard n k m := by
  simp only [inner_as_set,lines_as_set,Set.ncard_coe_finset]
  exact fixed_cardinal hn hi hk

end Directions
