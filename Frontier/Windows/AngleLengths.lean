/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleLong

/-!
# A bounded number of distance classes at a regular endpoint
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

def normClass (P : Finset ℂ) (L : ℕ) (x y : ℂ) :=
  (outer P x y).card*L/P.card

def bulk (P : Finset ℂ) (L : ℕ) (x y : ℂ) :=
  P.card ≤ (outer P x y).card*L

theorem class_range (P : Finset ℂ) (L : ℕ) (x y : ℂ) :
    normClass P L x y ∈ range (L+1) := by
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  unfold normClass
  rcases Nat.eq_zero_or_pos P.card with h|h
  · rw [h,Nat.div_zero]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ h
  rw [mul_comm L]
  exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_right _ (card_filter_le ..))

theorem same_class (hx : x ∈ P) (hy : Doubles P x y) (hb : bulk P L x p)
    (he : normClass P L x y = normClass P L x p) : ‖y-x‖ ≤ 16*‖p-x‖ := by
  by_contra! ht
  have hp : outer P x p ⊆ inner P x y := by
    intro z hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,by linarith⟩
  have hc := (Nat.mul_le_mul_left 2 (card_le_card hp)).trans hy
  unfold normClass at he
  have hn := card_pos.mpr ⟨x,hx⟩
  have hs := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_of_le he.le)
  rw [Nat.succ_mul] at hs
  have hh := Nat.mul_le_mul_right L hc
  unfold bulk at hb
  have h := Nat.div_mul_le_self ((outer P x p).card*L) P.card
  rw [mul_assoc] at hh
  omega

theorem short_fan (P : Finset ℂ) (L : ℕ) (x : ℂ) :
    (P.filter fun p => ¬bulk P L x p).card*L ≤ P.card := by
  let U := P.filter fun p => ¬bulk P L x p
  rcases U.eq_empty_or_nonempty with h|h
  · change U.card*L ≤ P.card
    rw [h,card_empty,zero_mul]
    exact Nat.zero_le _
  obtain ⟨y,hy,hm⟩ := exists_max_image U (fun p => ‖p-x‖) h
  have hu : U ⊆ outer P x y := by
    intro z hz
    have h := hm _ hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,by linarith [norm_nonneg (z-x)]⟩
  exact (Nat.mul_le_mul_right _ (card_le_card hu)).trans (lt_of_not_ge (mem_filter.mp hy).2).le

theorem short_fans (P : Finset ℂ) (L : ℕ) :
    (P.offDiag.filter fun e => ¬bulk P L e.1 e.2).card*L ≤ P.card^2 := by
  let U := P.offDiag.filter fun e => ¬bulk P L e.1 e.2
  have h : U.filter (fun e => e.1 ∈ P) = U := by
    apply filter_true_of_mem
    intro e he
    exact (mem_offDiag.mp (mem_filter.mp he).1).1
  calc
    _ = (∑ x ∈ P, (fan U x).card)*L := by
      unfold fan
      rw [sum_card_fiberwise_eq_card_filter,h]
    _ ≤ ∑ _ ∈ P, P.card := by
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      apply le_trans _ (short_fan P L x)
      apply Nat.mul_le_mul_right
      apply card_le_card_of_injOn Prod.snd
      · intro e he
        obtain ⟨he,hx⟩ := mem_filter.mp he
        obtain ⟨he,hg⟩ := mem_filter.mp he
        rw [hx] at hg
        exact mem_filter.mpr ⟨(mem_offDiag.mp he).2.1,hg⟩
      exact fun _ ha _ hb hh => Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hh
    _ = _ := by rw [sum_const,smul_eq_mul,sq]

theorem norm_direction (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hp : p ∈ P)
    (hne : x ≠ p) (ht : |slope x p| ≤ 1) : ‖p-x‖ ≤ 2*|(p-x).re| := by
  have h := abs_level_eq (hc.re_ne hx hp hne) 0
  rw [level,zero_mul,sub_zero,sub_zero] at h
  have hm := mul_le_of_le_one_left (abs_nonneg (p-x).re) ht
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [h,hm])

end Directions.BandGap.Lift.Angles
