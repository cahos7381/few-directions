module

public import Directions.NearMinimum.DilationBalance

/-!
# Normalized displacement expansion from additive energy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}
    {G : Finset (ℝ × ℂ)}

theorem mixed_bound (hp : General P) (hs : S ⊆ P) (hv : Valid s S) :
    (work P S s)^5 ≤ 65536*S.card^6*P.card^6*additive P := by
  rcases Nat.eq_zero_or_pos (work P S s) with hc|hc
  · rw [hc,zero_pow (by decide)]
    omega
  have ha : work P S s ≤ S.card*additive P :=
    (heavy hs hv).trans (Nat.mul_le_mul_right _ card_image_le)
  let m := 4*S.card*additive P/work P S s
  have hm : 0<m := Nat.div_pos (by linarith only [ha,Nat.zero_le (S.card * additive P)]) hc
  apply balance (n:=P.card) (r:=S.card) (m:=m) hc rfl _ (split_work P S s m)
  · apply le_trans (light hp ((filter_subset ..).trans hs) (fun _ h => hv _ (mem_filter.mp h).1)
      (rare_bound S s m) hm)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_filter_le ..) _)))
  exact (Nat.mul_le_mul_right _ (heavy ((show common S s m ⊆ S from filter_subset ..).trans hs)
    (fun _ h => hv _ (mem_filter.mp h).1))).trans
      (by rw [mul_right_comm];exact Nat.mul_le_mul_right _ (common_size ..))

theorem energy_bound (hp : General P) (hv : Valid s P) :
    (work P P s)^5 ≤ 65536*P.card^12*additive P := by
  exact (mixed_bound hp (Subset.refl _) hv).trans_eq (by ring)

theorem subset_expansion {A : Finset (ℂ × ℂ)} (hp : General P) (hv : Valid s P)
    (hs : A ⊆ P ×ˢ P) :
    A.card^10 ≤ 65536*P.card^12*additive P*(A.image (view s)).card^5 := by
  have ht := (image_bound A (view s)).trans (Nat.mul_le_mul_left _ (energy_sub hs _))
  calc
    _ = (A.card^2)^5 := by ring
    _ ≤ _ := Nat.pow_le_pow_left ht 5
    _ = (work P P s)^5*(A.image (view s)).card^5 := by rw [mul_pow,mul_comm];rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (energy_bound hp hv)

theorem expansion (hp : General P) (hv : Valid s P) :
    P.card^8 ≤ 65536*additive P*((P ×ˢ P).image (view s)).card^5 := by
  rcases Nat.eq_zero_or_pos P.card with hn|hn
  · rw [hn,zero_pow (by decide)]
    omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 12)
  have ht := subset_expansion hp hv (Subset.refl _)
  rw [card_product] at ht
  linarith only [ht]

end Dilations

end Directions
