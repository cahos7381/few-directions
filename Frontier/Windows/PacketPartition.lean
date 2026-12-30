/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketCouple

/-!
# Splitting observations into finitely many ordered pairs of classes
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open LineBound Filter Escape28.Clock

theorem coupled_grid (q K D : ℕ) :
    ∃ H C : ℕ, 0 < C ∧ ∀ L : ℕ, ∀ᶠ T : ℕ in atTop, ∀ {P X Y : Finset ℂ} {B : ℕ}
      {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {W : Finset (ℂ × ℂ)}
      {I : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℂ × ℂ},
      X.card ≤ D*T → P.card ≤ D*T → (∀ i < T, (G i).card ≤ K) →
      Set.InjOn p ↑I → (∀ a ∈ I, (p a).1 ∈ X ∧ (p a).2 ∈ P ∧
        p a ∈ W ∧ ¬Coupled W H L T C (p a).1 (p a).2 ∧
        ∃ j < T, GoodColumn Y s (G j) (p a).1 (p a).2) →
      (LineBound X B ∨ LineBound P B) → C*B < T → q*I.card < T^2 := by
  obtain ⟨H,C,hc,h⟩ := coupled_large q K D
  refine ⟨H,C,hc,?_⟩
  intro L
  filter_upwards [h L] with T ht P X Y B G s W I p hx hp hg hi he hl hb
  rw [←card_image_of_injOn hi]
  by_contra! hm
  have h₁ : I.image p ⊆ X ×ˢ P := by
    intro w hw
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨(he a ha').1,(he a ha').2.1⟩
  have h₂ : I.image p ⊆ goodFrames Y (tickets T G) s := by
    intro w hw
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hw
    obtain ⟨j,hj,z,hz,hg⟩ := (he a ha').2.2.2.2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hz.1.left,hz.1.right⟩,z,hz,
      mem_biUnion.mpr ⟨j,mem_range.mpr hj,hg⟩⟩
  obtain ⟨e,he',hv⟩ := ht hx hp hg h₁ h₂ hm hl hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he'
  exact (he a ha).2.2.2.1
    (hv.mono (image_subset_iff.mpr (fun b h => (he b h).2.2.1)) le_rfl)

variable {ι : Type*}

theorem coupled_partition (q K D : ℕ) (A : Finset ι) :
    ∃ H C : ℕ, 0 < C ∧ ∀ L : ℕ, ∀ᶠ T : ℕ in atTop,
      ∀ {R S : ι → Finset ℂ} {X Y Z : Finset ℂ} {B : ℕ} {W : ι → Finset (ℂ × ℂ)}
        {G : ℕ → Finset ℂ} {s : ℂ → ℂ} {I : Finset (ℤ × ℤ)} {p : ℤ × ℤ → ℂ × ℂ},
      X.card ≤ D*T → (∀ a ∈ A, (R a).card ≤ D*T ∧ (S a).card ≤ D*T ∧
        (LineBound (R a) B ∨ LineBound (S a) B)) →
      4*q*D*Z.card < T → C*B < T → (∀ i < T, (G i).card ≤ K) →
      Set.InjOn p ↑I → (∀ a ∈ I, p a ∈ X ×ˢ X ∧
        ((p a).1 ∈ Z ∨ (p a).2 ∈ Z ∨ ∃ i ∈ A, (p a).1 ∈ R i ∧ (p a).2 ∈ S i ∧
          p a ∈ W i ∧ ¬Coupled (W i) H L T C (p a).1 (p a).2) ∧
        ∃ j < T, GoodColumn Y s (G j) (p a).1 (p a).2) → q*I.card < T^2 := by
  obtain ⟨H,C,hc,h⟩ := coupled_grid (2*q*(A.card+1)) K D
  refine ⟨H,C,hc,?_⟩
  intro L
  filter_upwards [h L] with T ht R S X Y Z B W G s I p hx hr hz hb hg hi he
  let J (i : ι) := I.filter fun w => (p w).1 ∈ R i ∧ (p w).2 ∈ S i ∧ p w ∈ W i ∧
    ¬Coupled (W i) H L T C (p w).1 (p w).2
  let U := I.filter fun w => (p w).1 ∈ Z ∨ (p w).2 ∈ Z
  have hh (i) (h' : i ∈ A) : 2*q*(A.card+1)*(J i).card < T^2 := by
    have hJ : J i ⊆ I := filter_subset ..
    refine ht (Y:=Y) (s:=s) (W:=W i) (hr i h').1 (hr i h').2.1 hg
      (hi.mono (coe_subset.mpr hJ)) ?_ (hr i h').2.2 hb
    intro a hw
    obtain ⟨hw,h₁,h₂,h₃,h₄⟩ := mem_filter.mp hw
    exact ⟨h₁,h₂,h₃,h₄,(he a hw).2.2⟩
  have hU : 2*q*U.card < T^2 := by
    have hu : U.card ≤ 2*(X.card*Z.card) := by
      have hf : U.card ≤ ((X ×ˢ Z) ∪ (Z ×ˢ X)).card := by
        apply card_le_card_of_injOn p _ (hi.mono (coe_subset.mpr (filter_subset ..)))
        intro a ha
        obtain ⟨ha,h⟩ := mem_filter.mp ha
        obtain ⟨h₁,h₂⟩ := mem_product.mp (he a ha).1
        rcases h with h|h
        · exact mem_union_right _ (mem_product.mpr ⟨h,h₂⟩)
        exact mem_union_left _ (mem_product.mpr ⟨h₁,h⟩)
      apply (hf.trans (card_union_le ..)).trans
      rw [card_product,card_product,mul_comm Z.card,two_mul]
    calc
      _ ≤ 2*q*(2*(D*T*Z.card)) := Nat.mul_le_mul_left _
        (hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)))
      _ = 4*q*D*Z.card*T := by ring
      _ < T*T := Nat.mul_lt_mul_of_pos_right hz ((Nat.zero_le _).trans_lt hb)
      _ = _ := (sq _).symm
  have hJ : 2*q*(A.biUnion J).card ≤ T^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos A.card)
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)).trans
    rw [mul_left_comm,←mul_assoc,mul_sum]
    apply (sum_le_sum fun i h => (hh i h).le).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hs : I ⊆ U ∪ A.biUnion J := by
    intro w hw
    rcases (he w hw).2.1 with h|h|⟨i,h₁,h₂⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,Or.inl h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,Or.inr h⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,h₁,mem_filter.mpr ⟨hw,h₂⟩⟩)
  have hc' := Nat.mul_le_mul_left (2*q) ((card_le_card hs).trans (card_union_le ..))
  rw [mul_add,mul_assoc,mul_assoc,mul_assoc] at hc'
  rw [mul_assoc] at hJ hU
  omega

end Directions.BandGap.Lift.Rich
