module

public import Directions.Conic.LoomPay

/-!
A positive proportion of all adjacent side changes is necessary in
any sufficiently large counterexample to sharp direction rigidity.
All constants below are fixed independently of the input set.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers Views.Spread
variable {P A B X : Finset ℂ} {M L u r s C : ℕ}

theorem event_sum (P : Finset ℂ) (u L M : ℕ) :
    (∑ b ∈ range M, (events P u (b*L) ((b+1)*L)).card) ≤ (tagged P width u).card := by
  let t (a : ℂ × ℂ) := tick P a.1 a.2 / L
  calc
    _ ≤ ∑ b ∈ range M, ((tagged P width u).filter fun a => t a = b).card := by
      apply sum_le_sum
      intro b _
      apply card_le_card
      intro a ha
      obtain ⟨h,h₁,h₂⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h,Nat.div_eq_of_lt_le h₁ h₂⟩
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

theorem charged (hp : Regular P) (h : Sized r s C u)
    (hm : (lines P).card ≤ M*(96*r)) :
    (pairs P).card ≤ M*((P.card+P.card)*(3*r-1)) +
      (turns P).card*(1+96*r)*(96*r) + 1536*(tagged P width u).card := by
  have hr := h.pos.2
  have hs : (slopeSet P).card ≤ (lines P).card := by
    rw [card_lines]
    exact card_image_le
  have he := clean_sum hp (by omega : 0 < 96*r) (hs.trans hm)
  have ht (b : ℕ) (_ : b ∈ range M) :
      (clean P (b*(96*r)) ((b+1)*(96*r))).card ≤
        (P.card+P.card)*(3*r-1) + 1536*(events P u (b*(96*r)) ((b+1)*(96*r))).card +
        (mixed P (b*(96*r)) ((b+1)*(96*r))).card * (96*r)^2 := by
    rw [Nat.add_mul,one_mul]
    exact clean_to_tags hp _ h
  have h' := sum_le_sum ht
  rw [sum_add_distrib,sum_add_distrib,sum_const_nat (m := (P.card+P.card)*(3*r-1))
    (fun _ _ => rfl),card_range,← mul_sum,← sum_mul] at h'
  linarith only [he,h',Nat.mul_le_mul_left 1536 (event_sum P u (96*r) M),
    Nat.mul_le_mul_right ((96*r)^2) (mixed_sum hp (96*r) M)]

def turnCost (r : ℕ) := 768*(1+96*r)*r

theorem tag_coverage (hp : Regular P) (h : Sized r s C u) (hs : 96*r ≤ P.card)
    (hm : (lines P).card ≤ 2*P.card) (hk : turnCost r*(turns P).card ≤ P.card^2) :
    P.card^2 ≤ 12288*(tagged P width u).card := by
  obtain ⟨M,hM,hb⟩ := price (T:=(turns P).card*(1+96*r)) h.pos.2 hs
    (by unfold turnCost at hk;linarith only [hk])
  have h₁ := charged hp h (hm.trans hM)
  have h₂ := pair_count hp
  have h₃ : P.card*P.card ≤ 2*(pairs P).card + P.card := by omega
  linarith only [h₁,h₃,hb]

namespace Fixed

def sample := 4*12288*toll width + 1
def aspect := 2^24 + 2*factor 96
def ratio := 96*aspect
/-- Keep the Ramsey-scale constants behind an opaque choice to avoid
kernel reduction of an iterated tower. Its value is fixed by equality. -/
theorem supply (a b c d : ℕ) :
    ∃ s, s = a+b+c+d+1 ∧ 0 < s ∧ a ≤ s ∧ b ≤ s ∧ c ≤ s ∧ d ≤ s :=
  ⟨_,rfl,by omega,by omega,by omega,by omega,by omega⟩

def side := Classical.choose (supply (linearLimit 6 4 (budget 96))
  (linearLimit 6 4 (budget ratio)) (factor ratio*5) (32*width*sample))

theorem side_spec :
    side = linearLimit 6 4 (budget 96) + linearLimit 6 4 (budget ratio) +
      factor ratio*5 + 32*width*sample + 1 ∧
    0 < side ∧ linearLimit 6 4 (budget 96) ≤ side ∧ linearLimit 6 4 (budget ratio) ≤ side ∧
    factor ratio*5 ≤ side ∧ 32*width*sample ≤ side :=
  Classical.choose_spec (supply (linearLimit 6 4 (budget 96))
    (linearLimit 6 4 (budget ratio)) (factor ratio*5) (32*width*sample))

def radius := aspect*side

theorem sized : Sized radius side ratio sample := by
  have ha : 2^24 ≤ aspect := Nat.le_add_right _ _
  have hb : 2*factor 96 ≤ aspect := Nat.le_add_left _ _
  have hg : side ≤ radius := Nat.le_mul_of_pos_left _ (show 0 < aspect by omega)
  obtain ⟨_,h₀,h₁,h₂,h₃,h₄⟩ := side_spec
  have h₅ : 2^24*side ≤ radius := Nat.mul_le_mul_right _ ha
  refine ⟨⟨by omega,⟨by omega,by omega⟩,?_,?_,by omega⟩,h₅,h₄.trans hg⟩
  · unfold ratio radius;rw [Nat.mul_assoc]
  change factor 96 * (3*side) ≤ 2*(aspect*side)
  linarith only [Nat.mul_le_mul_right side hb,Nat.zero_le (factor 96*side)]

def cost := turnCost radius
def cutoff := 10^27*12288^11*2^5 + 1152000000 + 96*radius

theorem unpack {n a b c : ℕ} (hn : a+b+c ≤ n) : c ≤ n ∧ b ≤ n ∧ a ≤ n := by omega

theorem cutoff_parts {n : ℕ} (hn : cutoff ≤ n) :
    96*radius ≤ n ∧ 1152000000 ≤ n ∧ 10^27*12288^11*2^5 ≤ n := by
  exact unpack (a:=10^27*12288^11*2^5) (b:=1152000000) (c:=96*radius) hn

theorem cost_pos : 0 < cost := by
  have hr := sized.pos.2
  exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 768)
    (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right _ _))) hr

end Fixed

theorem turn_density_curve (hp : Regular P) (hn : Fixed.cutoff ≤ P.card)
    (hk : Fixed.cost*(turns P).card ≤ P.card^2) (hm : (lines P).card ≤ 2*P.card) :
    ∃ X, Full P X ∧ P.card < 4*12288*X.card := by
  obtain ⟨hs,h₀,_⟩ := Fixed.cutoff_parts hn
  have he := tag_coverage hp Fixed.sized hs hm hk
  exact score_gain hp (by omega) (show 0 < width by unfold width;positivity)
    (show 0 < Fixed.sample from Nat.succ_pos _) (Nat.le_succ _) he

theorem turn_density_principal (hp : Regular P) (hn : Fixed.cutoff ≤ P.card)
    (hk : Fixed.cost*(turns P).card ≤ P.card^2) (hm : (lines P).card ≤ 2*P.card) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card+2 ∧
      ∀ B ⊆ P, OnConic B → 6 < B.card → B ⊆ X := by
  obtain ⟨X,hX,hc⟩ := turn_density_curve hp hn hk hm
  obtain ⟨_,h₁,h₂⟩ := Fixed.cutoff_parts hn
  have he : P.card < 1024*12288^3*X.card := hc.trans_le
    (Nat.mul_le_mul_right _ (by decide))
  exact principal hp.gen (show 0 < 12288 by decide) (by decide : 2 ≤ 2)
    h₂ h₁ hm hX.sub hX.conic he

/-- A fixed small positive density of adjacent side changes is permitted.
No convexity or hull-size assumption is made. -/
theorem turn_density_rigid (hp : Regular P) (hn : Fixed.cutoff ≤ P.card)
    (hk : Fixed.cost*(turns P).card ≤ P.card^2)
    (hm : 2*(lines P).card+3 < 3*P.card) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card := by
  obtain ⟨A,ha,hq,he,-⟩ := turn_density_principal hp hn hk (by omega)
  have h₁ := (Fixed.cutoff_parts hn).2.1
  apply Wiring.polygon_of_ellipse hp.gen _ (by omega) hm
  apply Corners.conic_rigid hp.gen ha (by omega) hq (by omega)
  nlinarith [show P.card ≤ 3*(2*A.card-(lines P).card) by omega]

theorem necessary_many_turns (hp : Regular P) (hn : Fixed.cutoff ≤ P.card)
    (hm : 2*(lines P).card+3 < 3*P.card)
    (hne : ¬∃ F : PlaneMap, P.image F ⊆ roots (lines P).card) :
    P.card^2 < Fixed.cost*(turns P).card :=
  lt_of_not_ge fun h => hne (turn_density_rigid hp hn h hm)
end Directions.Wiring.Sectors
