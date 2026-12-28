module

public import Directions.Occupancy.RichBundle

/-!
# Fifth-power interpolation for multiplicities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


open Scene Scene.Pull Table
variable {G : ℕ × ℂ → Finset ℂ}

theorem share (K : ℕ) (F : Finset (ℕ × ℂ)) (G : ℕ × ℂ → Finset ℂ) :
    ∑ e ∈ F, K / rate G F e ≤ (F.image G).card*K := by
  rw [←smul_eq_mul,←sum_const,←sum_fiberwise_of_maps_to
    (show ∀ e ∈ F, G e ∈ F.image G from fun _ h => mem_image_of_mem _ h)]
  apply sum_le_sum
  intro X _
  let S := F.filter fun e => G e=X
  have he (e) (h : e ∈ S) : K / rate G F e=K/S.card := by rw [rate,(mem_filter.mp h).2]
  rw [sum_congr rfl he,sum_const,smul_eq_mul]
  exact Nat.mul_div_le _ _

theorem price_term (D K : ℕ) (hp : d^5*c ≤ w^4) (hs : m ≤ c) (hm : 0<m) :
    D^4*K*d ≤ D^5*w + K^5/m := by
  by_cases he : K*d ≤ D*w
  · apply le_add_right
    rw [mul_assoc,pow_succ D 4,mul_assoc]
    exact Nat.mul_le_mul_left _ he
  have hd : 0<d := by by_contra! hn;rw [show d=0 by omega,mul_zero] at he;omega
  have hh := (Nat.mul_le_mul_left (D^4) hp).trans
    (show D^4*w^4 ≤ (K*d)^4 by rw [←mul_pow];exact Nat.pow_le_pow_left (by omega) _)
  have ht : D^4*K*d*m ≤ K^5 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hd 4)
    calc
      _ ≤ D^4*K*d*c*d^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = K*(D^4*(d^5*c)) := by ring
      _ ≤ K*(K*d)^4 := Nat.mul_le_mul_left K hh
      _ = _ := by ring
  exact le_add_left (Nat.le_div_iff_mul_le hm |>.mpr ht)


variable (p : Scene.Pull a b E O Q A H)
include p

theorem norm (hs : F ⊆ E) (g : Pieces b F O Q A G) (hc : H^2 ≤ I.card) :
    (∑ e ∈ F, b.mult e)^5 ≤ 2*(40000:ℕ)^4*I.card^8*(F.image G).card := by
  let D := ∑ e ∈ F, b.mult e
  let W := 20000 * I.card^2
  have hw : (∑ e ∈ F, width a b Q e) ≤ W := by
    apply le_trans (sum_le_sum_of_subset hs)
    simp only [width,sum_add_distrib]
    have ht := (sum_le_sum_of_subset (f := fun e => charge (b.mult e)) p.events).trans (b.moment hc)
    unfold W
    linarith only [ht,p.copies_sum,Nat.zero_le (I.card^2)]
  have he (e) (he : e ∈ F) : D^4*(2*W)*b.mult e ≤ D^5*width a b Q e + (2*W)^5/rate G F e :=
    price_term D _ (price a b Q e) (control p hs g he)
      (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩)
  have hm := sum_le_sum he
  rw [←mul_sum,sum_add_distrib,←mul_sum] at hm
  have hl : D^4*(2*W)*D ≤ D^5*W + (F.image G).card*(2*W)^5 :=
    hm.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hw) (share ..))
  by_cases h : 0 < W
  · apply Nat.le_of_mul_le_mul_right _ h
    have hh : 40000^4*I.card^8 = (2*W)^4 := by unfold W;ring
    rw [mul_assoc 2,hh]
    change D^5*W ≤ _
    linarith only [hl,Nat.zero_le (W^5*(F.image G).card)]
  have hv := (sum_le_sum_of_subset (f:=b.mult) (hs.trans p.events)).trans (b.total_mult (Subset.refl _))
  unfold W at h
  have hz : ∑ e ∈ F, b.mult e=0 := by omega
  rw [hz];simp

end Rich

end Views

end Directions
