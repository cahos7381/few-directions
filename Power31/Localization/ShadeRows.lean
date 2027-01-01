/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeIncidence
public import Power31.Localization.ShadeInverse

/-!
# Removing the dense traces before applying the incidence-preserving inverse theorem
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


variable {f g : ℂ → ℂ}

def mask (P U : Finset ℂ) (S C : ℕ) :=
  (thick P U S C).biUnion fun X => (U ∩ X) ×ˢ (U ∩ X)

theorem no_mask (hu : U ⊆ P) (hb : LineBound P B)
    (ht : C*(B+1)^(Rich.power C+1) < S) (hl : 11*C < S)
    (hs : E ⊆ U ×ˢ U) (hd : Disjoint E (mask P U S C)) (h : RowGift U U E S C) :
    False := by
  rcases h with ⟨d,A,hA,hn,he⟩|⟨x,hx,A,hA,ha,ho,hn,hh⟩
  · have h₀ : A ⊆ P := by
      intro x hx
      exact hu (mem_product.mp (hs (Rich.mem_parallel.mp (hA hx)))).1
    have h₁ := Rich.energy_power (hb.mono h₀) he
    exact ht.not_ge (hn.trans (Nat.mul_le_mul_left _ (h₁.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))))
  have he : 11 < A.card := by
    rw [mul_comm] at hl
    exact Nat.lt_of_mul_lt_mul_left (hl.trans_le hn)
  obtain ⟨X,hf,h₁⟩ := Observers.extend (insert_subset (hu hx) (hA.trans hu)) ho
  have h₂ : A ⊆ X := (subset_insert ..).trans h₁
  have hg := full_general hf ha h₂ he.le
  have hm : X ∈ thick P U S C := in_thick.mpr
    ⟨hf,hg,hn.trans (Nat.mul_le_mul_left _ (card_le_card (subset_inter hA h₂)))⟩
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < A.card)
  exact disjoint_left.mp hd (hh y hy) (mem_biUnion.mpr ⟨X,hm,mem_product.mpr
    ⟨mem_inter.mpr ⟨hx,h₁ (mem_insert_self ..)⟩,mem_inter.mpr ⟨hA hy,h₂ hy⟩⟩⟩)

theorem unmasked_words (q D H : ℕ) :
    ∃ C, 0 < C ∧ ∀ {P U : Finset ℂ} {S B k : ℕ} {E : Finset (ℂ × ℂ)} {f g : ℂ → ℂ},
      Rank.Projection.Clean P → LineBound P B → U ⊆ P → U.card ≤ D*S →
      C*(B+1)^(Rich.power C+1) < S → 11*C < S →
      E ⊆ U ×ˢ U → Disjoint E (mask P U S C) → (∀ e ∈ E, Word P H f g e) →
      (∀ e ∈ E, tick P e.1 e.2/S = k) → q*E.card < S^2 := by
  let K := q+D+(2*H+1)^3
  obtain ⟨C,hc,h⟩ := row_inverse K
  refine ⟨C,hc,?_⟩
  intro P U S B k E f g hp hb hu hd ht hl hs hm he hk
  have hn : 0 < S := by omega
  have hw := words_bound hp hn he hk
  have h₁ : U.card ≤ K*S := hd.trans (Nat.mul_le_mul_right _ (by unfold K;omega))
  have h₂ : C*B < S := lt_of_le_of_lt (Nat.mul_le_mul_left _
    ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))) ht
  by_contra! h₃
  apply no_mask hu hb ht hl hs hm
  exact h (words_sample he) hs h₁ h₁
    (h₃.trans (Nat.mul_le_mul_right _ (by unfold K;omega)))
    (hw.trans (Nat.mul_le_mul_right _ (by unfold K;omega))) (hb.mono hu) h₂

theorem masked_words (hc : Rank.Projection.Clean P) (hu : U.card ≤ D*S)
    (hs : 2*(C*(4*(2*C*D+1))) < S) (hj : 0 < J) (hl : J ≤ S)
    (hb : q*(2*((D+1)^2*20102)) ≤ J)
    (ht : q*(rate J*remainder J t) ≤ S^2)
    (hw : Within P U i r (D*S)) (hd : Disjoint E (lit P J t)) :
    q*(E ∩ mask P U S C).card ≤ 2*C*D*(2*S^2) := by
  let Z := thick P U S C
  let W := fun X => E ∩ ((U ∩ X) ×ˢ (U ∩ X))
  have h₁ : E ∩ mask P U S C ⊆ Z.biUnion W := by
    intro e h
    obtain ⟨he,h⟩ := mem_inter.mp h
    obtain ⟨X,hX,hh⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨X,hX,mem_inter.mpr ⟨he,hh⟩⟩
  have h₂ (X) (hx : X ∈ Z) : q*(W X).card ≤ 2*S^2 := by
    obtain ⟨hf,hg,_⟩ := in_thick.mp hx
    exact dark_small hc hf hg hj hl hb ht hw inter_subset_right (hd.mono_left inter_subset_left)
  apply (Nat.mul_le_mul_left _ ((card_le_card h₁).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum h₂).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (thick_bound hu hs)

end Directions.BandGap.Lift.Shelves
