/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoFiber

/-!
# A local inverse theorem retaining the prescribed target set
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


open Filter

def Dictionary (E : Finset (ℂ × ℂ)) (H S : ℕ) :=
  ∃ f g : ℂ → ℂ, Sample E f g ∧ (E.image (word f g)).card ≤ H*S

theorem Dictionary.restrict (hd : Dictionary E H S)
    {E' : Finset (ℂ × ℂ)} (hs : E' ⊆ E) : Dictionary E' H S := by
  obtain ⟨f,g,h,h'⟩ := hd
  exact ⟨f,g,h.restrict hs,(card_le_card (image_mono _ hs)).trans h'⟩

theorem row_gift_ratio (hx : X ⊆ U) (hy : Y ⊆ U) (hu : U ⊆ P)
    (hs : E ⊆ Y ×ˢ X) (hd : Disjoint E (mask P U S C))
    (hl : 11*C < S) (ha : C*Rich.minimumSize C 5 < S)
    (h : RowGift Y X E S C) : SixRatio X (Rich.width C*6) := by
  rcases h with ⟨d,A,hA,hn,he⟩|⟨x,hx',A,hA,ha,ho,hn,hh⟩
  · exact fiber_ratio hs hA (Nat.lt_of_mul_lt_mul_left (ha.trans_le hn)) he
  exfalso
  have he : 11 < A.card := by
    rw [mul_comm] at hl
    exact Nat.lt_of_mul_lt_mul_left (hl.trans_le hn)
  obtain ⟨Z,hf,h₁⟩ := Observers.extend
    (insert_subset (hu (hy hx')) (hA.trans (hx.trans hu))) ho
  have h₂ : A ⊆ Z := (subset_insert ..).trans h₁
  have hg := full_general hf ha h₂ he.le
  have hm : Z ∈ thick P U S C := in_thick.mpr
    ⟨hf,hg,hn.trans (Nat.mul_le_mul_left _ (card_le_card (subset_inter (hA.trans hx) h₂)))⟩
  obtain ⟨y,hy'⟩ := card_pos.mp (by omega : 0 < A.card)
  exact disjoint_left.mp hd (hh y hy') (mem_biUnion.mpr ⟨Z,hm,mem_product.mpr
    ⟨mem_inter.mpr ⟨hy hx',h₁ (mem_insert_self ..)⟩,mem_inter.mpr ⟨hx (hA hy'),h₂ hy'⟩⟩⟩)

theorem local_inverse (D q H : ℕ) (hd : 0 < D) :
    ∃ C J M : ℕ, 0 < C ∧ 0 < J ∧ ∀ t : ℕ, ∀ᶠ S : ℕ in atTop,
    ∀ {P U X Y : Finset ℂ} {E : Finset (ℂ × ℂ)} {i : ℕ} {r : ℤ},
      Rank.Projection.Clean P → Within P U i r (D*S) → U.card ≤ D*S →
      X ⊆ U → Y ⊆ U → E ⊆ Y ×ˢ X → S^2 ≤ q*E.card → Disjoint E (lit P J t) →
      Dictionary E H S → LineBound X (S/(2*C)) → SixRatio X M := by
  let K := 2*q+D+H
  obtain ⟨C,hc,h⟩ := row_inverse K
  let W := 2*C*D
  let a := 4*q*W
  let J := a*(2*((D+1)^2*20102))+1
  have hj : 0 < J := Nat.succ_pos _
  refine ⟨C,J,Rich.width C*6,hc,hj,fun t => ?_⟩
  filter_upwards [eventually_gt_atTop (11*C),eventually_gt_atTop (C*Rich.minimumSize C 5),
    eventually_gt_atTop (2*(C*(4*(2*C*D+1)))),eventually_ge_atTop J,
    eventually_ge_atTop (a*(rate J*remainder J t))]
    with S hl ha hs hJ ht P U X Y E i r hp hw hu hx hy he hn hd' hw' hb
  let Z := mask P U S C
  have h₀ : a*(E ∩ Z).card ≤ W*(2*S^2) :=
    masked_words hp hu hs hj hJ (Nat.le_succ _) (ht.trans (Nat.le_self_pow (by decide) _)) hw hd'
  have h₁ : 2*q*(E ∩ Z).card ≤ S^2 := by
    have hW : 0 < W := by unfold W;positivity
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*W by positivity)
    calc
      _ = a*(E ∩ Z).card := by unfold a;ring
      _ ≤ W*(2*S^2) := h₀
      _ = _ := by ring
  have h₂ : S^2 ≤ 2*q*(E \ Z).card := by
    have hh := congrArg (q*·) (card_sdiff_add_card_inter E Z)
    rw [mul_add] at hh
    rw [mul_assoc] at h₁ ⊢
    omega
  have h₃ : C*(S/(2*C)) < S := by
    have hh := Nat.div_mul_le_self S (2*C)
    rw [mul_comm, mul_assoc] at hh
    omega
  have h₄ : U.card ≤ K*S := hu.trans (Nat.mul_le_mul_right _ (by unfold K;omega))
  obtain ⟨f,g,hf,hg⟩ := hw'.restrict (show E \ Z ⊆ E from sdiff_subset)
  apply row_gift_ratio hx hy hw.1 (sdiff_subset.trans he)
    (show Disjoint (E \ Z) Z from disjoint_left.mpr fun _ hh => (mem_sdiff.mp hh).2) hl ha
  exact h hf (sdiff_subset.trans he) ((card_le_card hy).trans h₄) ((card_le_card hx).trans h₄)
    (h₂.trans (Nat.mul_le_mul_right _ (by unfold K;omega)))
    (hg.trans (Nat.mul_le_mul_right _ (by unfold K;omega))) hb h₃

end Directions.BandGap.Lift.Shelves
