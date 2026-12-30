/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleEyes

/-!
# Uniform lower density at a center with a varying radius
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

section Density
variable {ι : Type*} {s : Finset ι} {T R' : ι → ℕ}

def coreInterval (M t r : ℕ) := Ico (2*t+M-r) (2*t+M+r)

theorem core_bound (ht : t ≤ M) (hr : R ≤ M) : coreInterval M t R ⊆ range (4*M) := by
  intro a ha
  have h := (mem_Ico.mp ha).2
  exact mem_range.mpr (by omega)

theorem core_size (t : ℕ) (hr : R ≤ M) : (coreInterval M t R).card = 2*R := by
  rw [coreInterval,Nat.card_Ico]
  omega

theorem core_far (hr : S ≤ R) (hf : ¬Close R t j) :
    Disjoint (coreInterval M t R) (coreInterval M j S) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨_,_⟩ := mem_Ico.mp ha
  obtain ⟨_,_⟩ := mem_Ico.mp hb
  unfold Close at hf
  omega

theorem cover_density (s : Finset ι)
    (hr : ∀ i ∈ s, R' i ≤ M)
    (hf : ∀ i ∈ s, q*(s.filter fun j => Close (R' i) (T i) (T j)).card ≤ R' i) :
    2*q*s.card ≤ (s.biUnion (fun i => coreInterval M (T i) (R' i))).card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · rw [he,card_empty,mul_zero];exact Nat.zero_le _
    obtain ⟨i,hi,hm⟩ := exists_max_image s R' he
    let U := s.filter fun j => Close (R' i) (T i) (T j)
    have hu : U ⊆ s := filter_subset ..
    have hne : U.Nonempty := ⟨i,mem_filter.mpr ⟨hi,by unfold Close;omega⟩⟩
    have hv : s \ U ⊆ s := sdiff_subset
    have h₁ := ih _ (sdiff_ssubset hu hne) (fun j hj => hr j (hv hj)) (by
      intro j hj
      exact (Nat.mul_le_mul_left _ (card_le_card
        (filter_subset_filter _ hv))).trans (hf j (hv hj)))
    let A := fun i => coreInterval M (T i) (R' i)
    have h₂ : Disjoint (A i) ((s \ U).biUnion A) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hb
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      exact disjoint_left.mp (core_far (hm _ hj) (fun h => hn (mem_filter.mpr ⟨hj,h⟩))) ha hj'
    have h₃ : A i ∪ ((s \ U).biUnion A) ⊆ s.biUnion A := by
      apply union_subset _ (biUnion_subset_biUnion_of_subset_left A hv)
      exact fun _ hx => mem_biUnion.mpr ⟨_,hi,hx⟩
    apply le_trans _ (card_le_card h₃)
    rw [card_union_of_disjoint h₂]
    have ht : (A i).card = 2*R' i := core_size _ (hr _ hi)
    rw [ht,←card_sdiff_add_card_eq_card hu,mul_add,add_comm]
    exact Nat.add_le_add ((mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (hf i hi))) h₁

theorem rare_bound (s : Finset ι) (T : ι → ℕ) (ht : ∀ i ∈ s, T i ≤ M) (q : ℕ) :
    q*(s.filter fun i => ∃ R ≤ M,
      q*(s.filter fun j => Close R (T i) (T j)).card < R).card ≤ 2*M := by
  let U := s.filter fun i => ∃ R ≤ M, q*(s.filter fun j => Close R (T i) (T j)).card < R
  have hu : U ⊆ s := filter_subset ..
  have hw (i : ι) : ∃ R, R ≤ M ∧ (i ∈ U →
      q*(U.filter fun j => Close R (T i) (T j)).card ≤ R) := by
    by_cases hi : i ∈ U
    · obtain ⟨R,hr,h⟩ := (mem_filter.mp hi).2
      exact ⟨R,hr,fun _ => (Nat.mul_le_mul_left _ (card_le_card
        (filter_subset_filter _ hu))).trans h.le⟩
    exact ⟨0,Nat.zero_le _,fun h => (hi h).elim⟩
  choose R hr h using hw
  have h₁ := cover_density U (fun i _ => hr i) h
  have h₂ : (U.biUnion fun i => coreInterval M (T i) (R i)) ⊆ range (4*M) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact core_bound (ht _ (hu hi)) (hr i) hx
  have h₃ := h₁.trans (card_le_card h₂)
  rw [card_range,mul_assoc] at h₃
  change q*U.card ≤ 2*M
  omega

end Density

end Directions.BandGap.Lift.Angles
