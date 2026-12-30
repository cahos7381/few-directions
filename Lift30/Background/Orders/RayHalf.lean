module

public import Lift30.Background.Orders.RayMass

/-!
# Two odd layers and the improvement for orders not divisible by four
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ray

open scoped Classical
open Wiring Corners Jet
variable {P A B U O : Finset ℂ} {a b c d p q x y : ℂ} {F : PlaneMap}
  {h m n v o r s k j L M W : ℕ}

open Duo LinearBound

theorem split_half (ho : Odd k) (hx : x^(2*k) = 1) :
    x ∈ layer k 1 ∪ layer k (-1) := by
  have hk : 0 < k := ho.pos
  rw [mem_union,mem_layer hk one_ne_zero,mem_layer hk (by norm_num),one_pow,ho.neg_one_pow]
  rw [mul_comm,pow_mul] at hx
  exact sq_eq_one_iff.mp hx

theorem cross_four (I J U V : Finset ℂ)
    (h₁ : (I ∩ U).card ≤ 4) (h₂ : (I ∩ V).card ≤ 4)
    (h₃ : (J ∩ U).card ≤ 4) (h₄ : (J ∩ V).card ≤ 4) :
    ((I ∪ J) ∩ (U ∪ V)).card ≤ 16 := by
  rw [union_inter_distrib_right,inter_union_distrib_left,inter_union_distrib_left]
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add h₁ h₂))
    ((card_union_le ..).trans (Nat.add_le_add h₃ h₄)))

theorem half_dark (hg : General P) (hs : A ⊆ P) (hh : 0 < h) (ha : A ⊆ roots h)
    (he : ¬4 ∣ h) (hp : p ∈ poles P) :
    A.card - 16 ≤ (outside h A p).card := by
  rcases Nat.even_or_odd h with he'|ho
  · obtain ⟨k,rfl⟩ := even_iff_two_dvd.mp he'
    have ho : Odd k := by rw [Nat.odd_iff]; omega
    have ht := card_sdiff_add_card_inter (A.image (fan p)) (layer (2*k) (-1))
    rw [card_image_of_injOn (hg.fan_injective (pole hp).1 hs (avoids ha hh hp))] at ht
    have ha' : A ⊆ layer k 1 ∪ layer k (-1) :=
      fun x hx => split_half ho ((mem_roots hh).mp (ha hx))
    have hd : layer (2*k) (-1) ⊆ layer k 1 ∪ layer k (-1) := by
      intro x hx
      apply split_half ho
      rw [(mem_layer hh (by norm_num)).mp hx,(even_two_mul _).neg_one_pow]
    have hl := card_le_card (inter_subset_inter (image_mono (fan p) ha') hd)
    rw [image_union] at hl
    have h₁ : Arc (layer k 1) k := ⟨ho.pos,1,norm_one,Subset.refl _⟩
    have h₂ : Arc (layer k (-1)) k := ⟨ho.pos,-1,by simp,Subset.refl _⟩
    have hc {B C : Finset ℂ} (b : Arc B k) (c : Arc C k) :=
      b.odd_old c ho (pole hp).2.1 (pole hp).2.2
    have hb := hl.trans (cross_four _ _ _ _ (hc h₁ h₁) (hc h₁ h₂) (hc h₂ h₁) (hc h₂ h₂))
    unfold outside
    omega
  have := odd_dark hg hs hh ha ho hp
  omega

theorem half_mass (hg : General P) (hs : A ⊆ P) (hh : 0 < h) (ha : A ⊆ roots h)
    (he : ¬4 ∣ h) :
    (poles P).card * (A.card-16)^2 ≤ (free P h).card * (48*(poles P).card + 2*A.card) :=
  energy hs hh ha (fun _ => half_dark hg hs hh ha he)
    (fun _ hp _ hq hd => (meet ha hh hp hq hd).2.2 he)

end Ray

end Directions
