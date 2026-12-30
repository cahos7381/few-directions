/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichRadial

/-!
# Counting lifted configurations with a sparse frame dictionary
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

variable {D : Finset ℂ} {G : ℂ → Finset ℂ} {k m H : ℕ}

def Thin (P : Finset ℂ) (K L : ℕ) :=
  ∀ ⦃V : Finset Sift.Five⦄, V.card ≤ L*P.card →
    ∀ s : ℂ → ℂ, K*(LineBound.goodFrames P V s).card < P.card^2

theorem library_size (hg : ∀ d ∈ D, (G d).card ≤ B) (hd : D.card ≤ m*P.card)
    (hn : Thin P K (m*(B^2*(k*B)^3))) :
    K*(library P D G B k).card ≤ (D.card*B^2)^2 * P.card^2 := by
  have he (a) (ha : a ∈ tags D G B ×ˢ tags D G B) : K*(stack P D G k a).card ≤ P.card^2 := by
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp (mem_product.mp ha).2
    have hh : a.2.1 = q := mem_singleton.mp (mem_product.mp hq').1
    have hb := dictionary_size hg k a.1.1 (hh.symm ▸ hq : a.2.1 ∈ D)
    have hu := hb.trans (Nat.mul_le_mul_right _ hd)
    rw [mul_right_comm m] at hu
    exact (Nat.mul_le_mul_left _ card_image_le).trans
      (hn hu (mate P a.1.2)).le
  apply (Nat.mul_le_mul_left K card_biUnion_le).trans
  rw [mul_sum]
  have hh := sum_le_card_nsmul _ _ _ he
  rw [nsmul_eq_mul,Nat.cast_id,card_product,← sq] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (tags_size hg) _))


theorem catalogue_bound (hg : ∀ d ∈ D, (G d).card ≤ B)
    (hd : D.card ≤ m*P.card) (hn : Thin P K (m*(B^2*(k*B)^3))) (hk : 0 < k)
    (H : ℕ) :
    k*K*(catalogue P D G B k H).card ≤
      k*((D.card*B^2)^2 * P.card^2) + 3*K*((8*k*H*D.card + 1152*D.card^2)*(P.card^2*B^4)) := by
  have hu : (catalogue P D G B k H).card ≤
      (library P D G B k).card + 3*(spoil P D G B k H).card := by
    let S := spoil P D G B k H
    let A := library P D G B k
    have h₁ := card_union_le (A ∪ S ∪ S.image rotate) (S.image flip)
    have h₂ := card_union_le (A ∪ S) (S.image rotate)
    have h₃ := card_union_le A S
    have h₄ : (S.image rotate).card ≤ S.card := card_image_le
    have h₅ : (S.image flip).card ≤ S.card := card_image_le
    change (A ∪ S ∪ S.image rotate ∪ S.image flip).card ≤ A.card + 3*S.card
    omega
  have he : k*(spoil P D G B k H).card ≤
      (8*k*H*D.card+1152*D.card^2)*(P.card^2*B^4) := by
    apply (Nat.mul_le_mul_left k (spoil_size P hg k H)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (crowded_size D hk H)
  apply (Nat.mul_le_mul_left (k*K) hu).trans
  rw [mul_add]
  apply Nat.add_le_add
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left k (library_size hg hd hn)
  rw [show k*K*(3*(spoil P D G B k H).card) = 3*K*(k*(spoil P D G B k H).card) by ring]
  exact Nat.mul_le_mul_left _ he


theorem configuration_bound {C : Coordinates} (hg : ∀ d ∈ D, (G d).card ≤ B)
    (hd : D.card ≤ m*P.card) (hn : Thin P K (m*(B^2*(k*B)^3))) (hk : 0 < k)
    {A : Finset Quad} (ha : ∀ w ∈ A, Configuration C P D G H w)
    (hl : ∀ w ∈ A, light P B w) :
    k*K*(A.filter Nonflat).card ≤
      k*((D.card*B^2)^2 * P.card^2) + 3*K*((8*k*H*D.card + 1152*D.card^2)*(P.card^2*B^4)) := by
  have hs : A.filter Nonflat ⊆ catalogue P D G B k H :=
    fun w hw => recorded_sub _ _ (hl w (mem_filter.mp hw).1) ((ha w (mem_filter.mp hw).1).record (mem_filter.mp hw).2)
  exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (catalogue_bound hg hd hn hk H)



theorem configuration_few (q m B : ℕ) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ {P D : Finset ℂ} {G : ℂ → Finset ℂ} {C : Coordinates}
      {L H : ℕ} {A : Finset Quad},
      LineBound P L → (C₀+4*q)*L < P.card → LineBound.limit 2 C₀ < P.card → Free P (tests C₀) →
      (∀ t ∈ D, (G t).card ≤ B) → D.card ≤ m*P.card → cutoff q m B * H ≤ P.card →
      (∀ w ∈ A, Configuration C P D G H w) → (∀ w ∈ A, light P B w) →
      q*A.card < P.card^4 := by
  let k := cutoff q m B
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨C₀,hc,h⟩ := local_frames k (m*(B^2*(k*B)^3))
  refine ⟨C₀,hc,?_⟩
  intro P D G C L H A hp hn ht hf hg hd hh ha hr
  have hl : 4*q*L < P.card := by
    rw [add_mul] at hn
    omega
  have hn' : C₀*L < P.card := by
    rw [add_mul] at hn
    omega
  have hp' : 0 < P.card := by omega
  have hf' : Thin P k (m*(B^2*(k*B)^3)) := fun _ => h hp hn' ht hf
  have hu := absorb hd hh (configuration_bound hg hd hf' hk ha hr)
  rw [mul_assoc k k, mul_assoc k (cost m B)] at hu
  have h' := Nat.le_of_mul_le_mul_left hu hk
  have hu : 2*q*(A.filter Nonflat).card < P.card^4 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    calc
      k*(2*q*(A.filter Nonflat).card) = 2*q*(k*(A.filter Nonflat).card) := by ring
      _ ≤ 2*q*(cost m B*P.card^4) := Nat.mul_le_mul_left _ h'
      _ = 2*q*cost m B*P.card^4 := by ring
      _ < k*P.card^4 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hp' _)
  have hv : 2*q*(A.filter fun w => ¬Nonflat w).card < P.card^4 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left (2*q) (configuration_flat hp ha)) ?_
    linarith only [Nat.mul_lt_mul_of_pos_right hl (pow_pos hp' 3)]
  rw [← card_filter_add_card_filter_not (s:=A) Nonflat]
  linarith only [hu,hv]

end Directions.BandGap.Lift.Rich
