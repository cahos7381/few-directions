/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichPower

/-!
# Dense translated strings with bounded two-sided satellites
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P : Finset ℂ} {K H M L : ℕ} {d w x : ℂ}

/-- Indices in a finite translate of an arithmetic progression. -/
def slots (A : Finset ℂ) (d w : ℂ) (M : ℕ) :=
  (range M).filter fun i => w-i • d ∈ A

/-- At least K+1 points on a translate, with a satellite on each side
of the designated point. The two satellites are H steps apart at most. -/
def Packet (A : Finset ℂ) (H K : ℕ) (d x : ℂ) : Prop :=
  ∃ w, ∃ j ∈ slots A d w (H*(K+1)), w-j • d=x ∧
    K < (slots A d w (H*(K+1))).card ∧
    ∃ i ∈ slots A d w (H*(K+1)), ∃ k ∈ slots A d w (H*(K+1)),
      i < j ∧ j < k ∧ k-i ≤ H

def centersOf (A : Finset ℂ) (H K : ℕ) (d : ℂ) :=
  A.filter (Packet A H K d)

theorem slots_mono (h : A ⊆ P) : slots A d w M ⊆ slots P d w M :=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,h (mem_filter.mp hi).2⟩

theorem Packet.mono (h : Packet A H K d x) (hs : A ⊆ P) : Packet P H K d x := by
  obtain ⟨w,j,hj,hx,hc,i,hi,k,hk,hh⟩ := h
  exact ⟨w,j,slots_mono hs hj,hx,hc.trans_le (card_le_card (slots_mono hs)),
    i,slots_mono hs hi,k,slots_mono hs hk,hh⟩

theorem centers_mono (h : A ⊆ P) : centersOf A H K d ⊆ centersOf P H K d := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h hx,he.mono h⟩

theorem middle_three {I : Finset ℕ} (h : 2 < I.card) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, i < j ∧ j < k := by
  have hn := card_pos.mp ((Nat.zero_le _).trans_lt h)
  have hc : ({I.min' hn,I.max' hn} : Finset ℕ).card ≤ 2 := by
    exact (card_insert_le ..).trans (by simp)
  obtain ⟨j,hj,ho⟩ := exists_mem_notMem_of_card_lt_card (hc.trans_lt h)
  simp only [mem_insert,mem_singleton,not_or] at ho
  exact ⟨_,I.min'_mem hn,j,hj,_,I.max'_mem hn,
    lt_of_le_of_ne (I.min'_le j hj) (Ne.symm ho.1),lt_of_le_of_ne (I.le_max' j hj) ho.2⟩

theorem no_centers (hH : 0 < H) (hs : X ⊆ A) (hn : ∀ x ∈ X, ¬Packet A H K d x) :
    (slots X d w (H*(K+1))).card ≤ 2*(K+1) := by
  let I := slots X d w (H*(K+1))
  have he : ∀ j ∈ I, j/H ∈ range (K+1) := fun _ hj =>
    mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp (mem_filter.mp hj).1))
  by_contra! hc
  have hm : ∃ b ∈ range (K+1), 2 < (I.filter fun j => j/H=b).card := by
    by_contra! h
    have hu := card_le_mul_card_image_of_maps_to he 2 h
    rw [card_range] at hu
    exact hc.not_ge hu
  obtain ⟨b,_,hb⟩ := hm
  obtain ⟨i,hi,j,hj,k,hk,hij,hjk⟩ := middle_three hb
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,_⟩ := mem_filter.mp hj
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  have hu : k-i ≤ H := by
    have hl := Nat.mod_add_div i H
    have hr := Nat.mod_add_div k H
    rw [hi'] at hl
    rw [hk'] at hr
    have := Nat.mod_lt k hH
    omega
  exact hn _ (mem_filter.mp hj).2 ⟨w,j,slots_mono hs hj,rfl,
    (lt_trans (by omega) hc).trans_le (card_le_card (slots_mono hs)),
    i,slots_mono hs hi,k,slots_mono hs hk,hij,hjk,hu⟩

theorem dense_centers (ha : A.Nonempty) (hk : (A-A).card ≤ L*A.card)
    (hH : H=4*L^3) (hl : 0 < L) (ht : ∀ i : ℕ, i < H*(K+1) → i • d ∈ A-A) :
    A.card ≤ 2*(centersOf A H K d).card := by
  let X := A \ centersOf A H K d
  let f (p : ℕ × ℂ) := p.1 • d+p.2
  have hm : ∀ p ∈ range (H*(K+1)) ×ˢ X, f p ∈ 2 • A - 1 • A := by
    intro p hp
    obtain ⟨hi,hx⟩ := mem_product.mp hp
    obtain ⟨y,hy,z,hz,he⟩ := mem_sub.mp (ht _ (mem_range.mp hi))
    rw [two_smul ℕ,one_smul]
    refine mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hy,_,(mem_sdiff.mp hx).1,rfl⟩,_,hz,?_⟩
    dsimp [f]
    rw [←he]
    abel
  have hb : (range (H*(K+1)) ×ˢ X).card ≤ 2*(K+1)*(2 • A - 1 • A).card := by
    refine card_le_mul_card_image_of_maps_to hm _ (fun w _ => ?_)
    have hn : ∀ x ∈ X, ¬Packet A H K d x := fun _ hx hp =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
    apply le_trans _ (no_centers (w:=w) (by rw [hH];positivity) sdiff_subset hn)
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hi,hx⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨hi,by rw [←he];dsimp only [f];rw [add_sub_cancel_left];exact hx⟩
    intro p hp q hq he
    have hh := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    dsimp only [f] at hh
    rw [he] at hh
    exact Prod.ext he (add_left_cancel hh)
  have hu := hb.trans (Nat.mul_le_mul_left _ (LineBound.iterated ha hk 2 1))
  rw [card_product,card_range,hH] at hu
  have hs : X.card + (centersOf A H K d).card = A.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(K+1)*L^3 by positivity)
  rw [show 2+1=3 by rfl] at hu
  linarith only [hu,congrArg (fun z => 4*(K+1)*L^3*z) hs]

end Directions.BandGap.Lift.Rich
