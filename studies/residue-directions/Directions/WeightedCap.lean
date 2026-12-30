/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.ResidueFan

/-!
# Weighted proper edge colorings

At a maximum-weight vertex the star and one edge of a new color
have total weight at least twice the total vertex weight. This avoids
any dependence on the number of color classes in excess of the star.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.MarkedSlope

variable {τ γ δ : Type*} {J : Finset τ} {c : τ → τ → γ} {w : τ → ℕ}
  {R : τ → τ → Finset δ} {D : Finset δ} {L n m : ℕ} {i j k : τ}

def spokes (J : Finset τ) (c : τ → τ → γ) (i : τ) : Finset γ :=
  (J.erase i).image (c i)

structure Proper (J : Finset τ) (c : τ → τ → γ) : Prop where
  symm : ∀ i j, c i j = c j i
  inj : ∀ i ∈ J, Set.InjOn (c i) ↑(J.erase i)

theorem Proper.spoke_card (h : Proper J c) (hi : i ∈ J) :
    (spokes J c i).card = J.card - 1 := by
  rw [spokes,card_image_of_injOn (h.inj i hi),card_erase_of_mem hi]

theorem spoke_sub (J : Finset τ) (c : τ → τ → γ) (hi : i ∈ J) :
    spokes J c i ⊆ allDirs c J := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hne.symm⟩,rfl⟩

theorem Proper.full (h : Proper J c) (hi : i ∈ J) (hc : (allDirs c J).card ≤ J.card-1) :
    spokes J c i = allDirs c J :=
  eq_of_subset_of_card_le (spoke_sub J c hi) (by rw [h.spoke_card hi]; exact hc)

structure Capacity (J : Finset τ) (c : τ → τ → γ) (w : τ → ℕ)
    (R : τ → τ → Finset δ) (D : Finset δ) (L : ℕ) : Prop extends Proper J c where
  sub : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → R i j ⊆ D
  price : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → w i + w j ≤ (R i j).card + L
  distinct : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ k ∈ J, ∀ a ∈ J, k ≠ a →
    c i j ≠ c k a → Disjoint (R i j) (R k a)

def used (J : Finset τ) (R : τ → τ → Finset δ) (i : τ) : Finset δ :=
  (J.erase i).biUnion (R i)

theorem Capacity.used_sub (h : Capacity J c w R D L) (hi : i ∈ J) :
    used J R i ⊆ D := by
  intro u hu
  obtain ⟨j,hj,huj⟩ := mem_biUnion.mp hu
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact h.sub _ hi _ hj hne.symm huj

theorem Capacity.star (h : Capacity J c w R D L) (hi : i ∈ J) :
    (J.card-1)*w i + (∑ j ∈ J.erase i, w j) ≤ (used J R i).card + (J.card-1)*L := by
  have hd : (↑(J.erase i) : Set τ).PairwiseDisjoint (R i) := by
    intro j hj k hk hn
    exact h.distinct _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      _ hi _ (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm ((h.inj i hi).ne hj hk hn)
  have he : (∑ j ∈ J.erase i, (w i + w j)) ≤ ∑ j ∈ J.erase i, ((R i j).card + L) := by
    refine sum_le_sum fun j hj => ?_
    exact h.price _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi] at he
  rwa [used,card_biUnion hd]

theorem Capacity.vertex (h : Capacity J c w R D L) (hi : i ∈ J) (hj : 2 ≤ J.card) :
    (∑ a ∈ J, w a) + (J.card-2)*w i ≤ D.card + (J.card-1)*L := by
  have he := (h.star hi).trans (Nat.add_le_add_right (card_le_card (h.used_sub hi)) _)
  rw [show J.card-1 = J.card-2+1 by omega,add_mul,one_mul] at he
  have hh := sum_erase_add J w hi
  rw [show J.card-1 = J.card-2+1 by omega]
  omega

theorem Capacity.extra (h : Capacity J c w R D L) (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J)
    (hjk : j ≠ k) (hu : c j k ∉ spokes J c i) :
    (used J R i).card + (R j k).card ≤ D.card := by
  have hd : Disjoint (used J R i) (R j k) := by
    apply disjoint_left.mpr
    intro u h₁ h₂
    obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp h₁
    have hn : c i v ≠ c j k := fun he => hu (mem_image.mpr ⟨v,hv,he⟩)
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    exact disjoint_left.mp (h.distinct _ hi _ hv hne.symm _ hj _ hk hjk hn) hv' h₂
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (h.used_sub hi) (h.sub _ hj _ hk hjk))

theorem max_except_pair (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (hw : ∀ a ∈ J, w a ≤ w i) :
    (∑ a ∈ J, w a) ≤ (J.card-2)*w i + w j + w k := by
  have hj' := mem_erase.mpr ⟨hjk,hj⟩
  have hb : (∑ a ∈ (J.erase k).erase j, w a) ≤ ∑ _a ∈ (J.erase k).erase j, w i :=
    sum_le_sum fun a ha => hw a (mem_of_mem_erase (mem_of_mem_erase ha))
  rw [sum_const,card_erase_of_mem hj',card_erase_of_mem hk,nsmul_eq_mul,Nat.cast_id] at hb
  rw [← sum_erase_add _ w hk,← sum_erase_add _ w hj']
  exact Nat.add_le_add_right (Nat.add_le_add_right hb _) _

/-- If the reduced cap has at least as many colors as vertices, the
weighted cost almost doubles. -/
theorem Capacity.double (h : Capacity J c w R D L) (hr : 2 ≤ J.card)
    (hc : J.card ≤ (allDirs c J).card) :
    2*(∑ a ∈ J, w a) ≤ D.card + J.card*L := by
  obtain ⟨i,hi,hw⟩ := exists_max_image J w (card_pos.mp (by omega))
  obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card
    (show (spokes J c i).card < (allDirs c J).card by rw [h.spoke_card hi]; omega)
  obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨hj,hjk⟩ := mem_filter.mp hj
  obtain ⟨hj,hk⟩ := mem_product.mp hj
  change j ≠ k at hjk
  change j ∈ J at hj
  change k ∈ J at hk
  have hu := h.extra hi hj hk hjk hv'
  have ha := h.price j hj k hk hjk
  have he := h.star hi
  have hb := max_except_pair hj hk hjk hw
  have hh := sum_erase_add J w hi
  have he₁ : (J.card-1)*w i = (J.card-2)*w i+w i := by
    rw [show J.card-1 = J.card-2+1 by omega,add_mul,one_mul]
  have he₂ : J.card*L = (J.card-1)*L+L := by
    rw [← Nat.succ_mul,show (J.card-1).succ = J.card by omega]
  omega

theorem even_pairs (f : τ → τ) (hf : ∀ i ∈ J, f i ∈ J ∧ f i ≠ i ∧ f (f i) = i) :
    Even J.card := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · exact ⟨0,rfl⟩
    obtain ⟨hb,hba,he⟩ := hf a ha
    have hb' := mem_erase.mpr ⟨hba,hb⟩
    have ht := ih ((J.erase a).erase (f a))
      (Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset ha))
    have hg : Even ((J.erase a).erase (f a)).card := by
      apply ht
      intro i hi
      obtain ⟨h₁,hi⟩ := mem_erase.mp hi
      obtain ⟨h₂,hi⟩ := mem_erase.mp hi
      obtain ⟨hu,hv,hw⟩ := hf i hi
      refine ⟨mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hu⟩⟩,hv,hw⟩
      · intro hz
        rw [hz,he] at hw
        exact h₂ hw.symm
      intro hz
      rw [hz] at hw
      exact h₁ hw.symm
    rw [card_erase_of_mem hb',card_erase_of_mem ha,Nat.even_iff] at hg
    have hpos := card_pos.mpr (show (J.erase a).Nonempty from ⟨_,hb'⟩)
    rw [card_erase_of_mem ha] at hpos
    rw [Nat.even_iff]
    omega

theorem Proper.even (h : Proper J c) (hr : 2 ≤ J.card) (hc : (allDirs c J).card ≤ J.card-1) :
    Even J.card := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hr
  let : Nonempty τ := ⟨a⟩
  have hv : c a b ∈ allDirs c J := mem_image.mpr
    ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩
  have hm (i : τ) (hi : i ∈ J) : ∃ j ∈ J.erase i, c i j = c a b :=
    mem_image.mp ((h.full hi hc).symm ▸ hv : c a b ∈ spokes J c i)
  choose! f hf he using hm
  apply even_pairs f
  intro i hi
  obtain ⟨hn,hj⟩ := mem_erase.mp (hf _ hi)
  refine ⟨hj,hn,h.inj _ hj (hf _ hj) (mem_erase.mpr ⟨hn.symm,hi⟩) ?_⟩
  rw [he _ hj,h.symm (f i) i,he _ hi]

theorem Capacity.large (h : Capacity J c w R D L) (hr : 8 ≤ J.card) :
    7*(∑ a ∈ J, w a) ≤ 4*(D.card + (J.card-1)*L) := by
  obtain ⟨i,hi,hw⟩ := exists_max_image J w (card_pos.mp (by omega))
  have hn := sum_le_card_nsmul J w (w i) hw
  simp only [nsmul_eq_mul,Nat.cast_id] at hn
  change (∑ a ∈ J, w a) ≤ J.card * w i at hn
  have h₁ := Nat.mul_le_mul_right (w i) (show 3*J.card ≤ 4*(J.card-2) by omega)
  rw [mul_assoc,mul_assoc 4] at h₁
  have hv := h.vertex hi (by omega)
  omega

/-- Only a four- or six-vertex one-factorization can survive under the
given numerical hypotheses. No representation over a field is needed. -/
theorem Capacity.rigid (h : Capacity J c w R D L) (hr : 3 ≤ J.card)
    (hm : 3*D.card ≤ 5*(∑ a ∈ J, w a)) (hl : 12*((J.card-1)*L) < ∑ a ∈ J, w a) :
    (J.card = 4 ∨ J.card = 6) ∧ (allDirs c J).card = J.card-1 := by
  have hc : (allDirs c J).card ≤ J.card-1 := by
    by_contra! hg
    have hu := h.double (by omega) (by omega)
    have hh := Nat.mul_le_mul_right L (show J.card ≤ 2*(J.card-1) by omega)
    rw [mul_assoc] at hh
    omega
  have he := h.even (by omega) hc
  rw [Nat.even_iff] at he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
  have hn := card_le_card (spoke_sub J c hi)
  rw [h.spoke_card hi] at hn
  refine ⟨?_,le_antisymm hc hn⟩
  by_cases hb : 8 ≤ J.card
  · have hu := h.large hb
    omega
  omega

theorem Capacity.six_upper (h : Capacity J c w R D L) (hr : J.card = 6)
    (hm : 3*D.card ≤ 5*(∑ a ∈ J, w a)) (hi : i ∈ J) :
    12*w i ≤ 2*(∑ a ∈ J, w a) + 15*L := by
  have hu := h.vertex hi (by omega)
  rw [hr] at hu
  omega

theorem Capacity.six_lower (h : Capacity J c w R D L) (hr : J.card = 6)
    (hm : 3*D.card ≤ 5*(∑ a ∈ J, w a)) (hi : i ∈ J) :
    2*(∑ a ∈ J, w a) ≤ 12*w i + 75*L := by
  have hu := sum_le_card_nsmul (J.erase i) (fun a => 12*w a)
    (2*(∑ a ∈ J, w a)+15*L) (fun a ha => h.six_upper hr hm (mem_of_mem_erase ha))
  rw [← mul_sum,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi,hr] at hu
  have hh := sum_erase_add J w hi
  omega

end Directions.MarkedSlope
