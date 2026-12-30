/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketString

/-!
# Long lines and a rational ratio list independent of their length
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A P : Finset ℂ} {K H M C B : ℕ} {d w x : ℂ}

theorem Packet.neighbors (h : Packet A H K d x) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p+q ≤ H ∧ x-p • d ∈ A ∧ x+q • d ∈ A := by
  obtain ⟨w,j,_,rfl,_,i,hi,k,hk,hij,hjk,hu⟩ := h
  refine ⟨k-j,j-i,by omega,by omega,by omega,?_,?_⟩
  · rw [sub_nsmul d hjk.le,show w-j • d-(k • d+ -(j • d))=w-k • d by abel]
    exact (mem_filter.mp hk).2
  rw [sub_nsmul d hij.le,show w-j • d+(j • d+ -(i • d))=w-i • d by abel]
  exact (mem_filter.mp hi).2

theorem Packet.line (h : Packet A H K d x) (hd : d ≠ 0) :
    ∃ X ⊆ A, x ∈ X ∧ Collinear ℝ (X : Set ℂ) ∧ K < X.card ∧
      ∀ y ∈ X, ∃ j : ℤ, j.natAbs ≤ H*(K+1) ∧ y=x+j • d := by
  obtain ⟨w,j,hj,rfl,hc,_⟩ := h
  let I := slots A d w (H*(K+1))
  let f (i : ℕ) := w - i • d
  have he (y) (hy : y ∈ I.image f) :
      ∃ k : ℤ, k.natAbs ≤ H*(K+1) ∧ y=w-j • d+k • d := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    refine ⟨(j:ℤ)-k,?_,?_⟩
    · have := mem_range.mp (mem_filter.mp hj).1
      have := mem_range.mp (mem_filter.mp hk).1
      omega
    rw [sub_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,add_sub,sub_add_cancel]
  refine ⟨_,image_subset_iff.mpr (fun i hi => (mem_filter.mp hi).2),mem_image_of_mem f hj,
    ?_,?_,he⟩
  · refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨w-j • d,d,?_⟩
    intro y hy
    obtain ⟨k,_,he'⟩ := he y hy
    exact ⟨k,by rw [Int.cast_smul_eq_zsmul];exact he'.trans (add_comm ..)⟩
  have hi : Function.Injective f := by
    intro i k h'
    have hs : (i:ℝ) • d = (k:ℝ) • d := by
      rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
      exact sub_right_injective h'
    exact Nat.cast_injective (R:=ℝ) (smul_left_injective ℝ hd hs)
  rwa [card_image_of_injective _ hi]

def width (C : ℕ) := 4*(doubling C)^3

def minimumSize (C K : ℕ) :=
  8*C*((doubling C)^(width C*(K+1)+1))^(width C*(K+1))

/-- At positive energy density, one common displacement supports
arbitrarily long packets at a fixed positive fraction of centers. -/
theorem energy_packets (hn : minimumSize C K < P.card)
    (he : P.card^3 ≤ C*Dilations.additive P) :
    ∃ d : ℂ, d ≠ 0 ∧ P.card ≤ 16*C*(centersOf P (width C) K d).card := by
  have hp := (Nat.zero_le _).trans_lt hn
  have hc : 0 < C := Nat.pos_of_ne_zero fun hc =>
    (pow_pos hp 3).not_ge (by simpa only [hc,zero_mul] using he)
  obtain ⟨A,hs,ha,hk⟩ := Progressions.extract hp he
  have hx : A.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le ha))
  have hh := Nat.lt_of_mul_lt_mul_left (by rw [minimumSize] at hn;exact hn.trans_le ha)
  obtain ⟨d,hd,ht⟩ := LineBound.box_collision (K:=doubling C)
    (L:=width C*(K+1)) hx hk hh
  have hu := dense_centers hx hk (L:=doubling C) (H:=width C) rfl
    (by unfold doubling; positivity) ht
  refine ⟨d,hd,ha.trans ?_⟩
  exact ((Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_left _
    (card_le_card (centers_mono hs))))).trans_eq (by ring))

end Directions.BandGap.Lift.Rich
