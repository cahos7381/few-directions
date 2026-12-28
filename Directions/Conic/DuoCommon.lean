module

public import Directions.Conic.DuoBudget
public import Directions.Occupancy.LookHalf

/-!
# A common conic by reading in both directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Views Corners

variable {P Q V A B T : Finset ℂ} {n D k : ℕ}

theorem small_enough (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n) :
    100*D^2 ≤ n := by
  have h₁ := Nat.pow_le_pow_right (show 0 < 8*D^2 by positivity) (by decide : 1 ≤ 7)
  rw [pow_one] at h₁
  omega

theorem room (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n) (hk : n ≤ 3*k) :
    7*10^29*((D+1)/2)^9*n^5 ≤ k^7 := by
  have h₁ := Nat.pow_le_pow_left hn 2
  have h₂ := Nat.pow_le_pow_left (show 4*((D+1)/2) ≤ 3*D by omega) 9
  have h₃ := Nat.mul_le_mul_right (D^9) (Nat.pow_le_pow_left hd 19)
  have h₄ : 3^7*(7*10^29*((D+1)/2)^9) ≤ n^2 := by
    linarith only [h₁,h₂,h₃,Nat.zero_le (D^9)]
  linarith only [Nat.mul_le_mul_right (n^5) h₄,Nat.pow_le_pow_left hk 7]

theorem restrict {U : Finset ℂ} (h : OnConic T) (hs : U ⊆ T) : OnConic U := by
  obtain ⟨q,hq,he⟩ := on_conic.mp h
  exact on_conic.mpr ⟨q,hq,fun x hx => he _ (hs hx)⟩

theorem combine (hg : General A) (he : OnConic A) (hh : OnConic (B ∪ T)) (ht : T ⊆ A)
    (hl : 5 ≤ T.card) : General (B ∪ A) ∧ OnConic (B ∪ A) := by
  obtain ⟨F,f,hf,h⟩ := standard_form hg (hl.trans (card_le_card ht)) he
  obtain ⟨q,hq⟩ := hf.equation
  have ha : ∀ x ∈ A.image F, eval x q = 0 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hq _).mpr (h _ hx)
  have hc : ∀ x ∈ (B ∪ A).image F, f x := by
    intro x hx
    rw [image_union] at hx
    rcases mem_union.mp hx with hx|hx
    · apply (hq x).mp
      by_contra hn
      have hh' : OnConic (insert x (T.image F)) :=
        restrict (hh.image_affine F)
          (by rw [image_union];exact insert_subset (mem_union_left _ hx) subset_union_right)
      have ht' := limit (hg.image_affine F) ha (image_mono F ht) hh' hn
      rw [card_image_of_injective _ F.injective] at ht'
      omega
    exact (hq x).mp (ha _ hx)
  have hu := (hf.general hc).image_affine F.symm
  rw [image_affine_symm] at hu
  exact ⟨hu,(hf.conic hc).pull⟩

theorem common (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hm : (crossCodes P Q).card ≤ D*n)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hl : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7) :
    ∃ A ⊆ P, ∃ B ⊆ Q, 2*n ≤ 3*A.card ∧ 2*n ≤ 3*B.card ∧
      General (A ∪ B) ∧ OnConic (A ∪ B) := by
  have hs' := small_enough hd hn
  have hn' := Nat.one_le_pow 2 D (by omega)
  have hm' := hm.trans (Nat.mul_le_mul_right n (show D ≤ 2*((D+1)/2) by omega))
  obtain ⟨B,hB,W,_,hg,he,_,hb⟩ := two_thirds_cross (by omega : 0 < (D+1)/2)
    (by omega : 0 < Q.card) ((card_le_card (part hs (Subset.refl Q))).trans (by rwa [hq]))
    (by rw [hq,←hp];exact card_le_card hs) hv (by rwa [hq])
  have hg' := hg.mono (show B ⊆ B ∪ W from subset_union_left)
  have he' := restrict he (show B ⊆ B ∪ W from subset_union_left)
  obtain ⟨U,hu,hc,hv'⟩ := half_conic hg' (by omega) he'
  have hk : n ≤ 3*U.card := by omega
  have h₀ : U.card ≤ Q.card := card_le_card (hu.trans hB)
  obtain ⟨A,hA,T,ht,_,hq',hT,ha⟩ := two_thirds_cross (by omega : 0 < (D+1)/2)
    (by omega : 0 < P.card)
    ((card_le_card (part (hu.trans hB) (Subset.refl P))).trans (by rwa [swap Q P,hp]))
    (by omega) hv' (by rw [hp];exact room hd hn hk)
  obtain ⟨h₁,h₂⟩ := combine hg' he' hq' (ht.trans hu) (by omega)
  exact ⟨A,hA,B,hB,by omega,by omega,h₁,h₂⟩


theorem saturated {S : Finset ℂ} {f : ℂ → Prop}
    (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hm : (crossCodes P Q).card ≤ D*n)
    (hs : S ⊆ P ∪ Q) (ha : 2*n ≤ 3*(P ∩ S).card) (hb : 2*n ≤ 3*(Q ∩ S).card)
    (hf : Standard f) (hu : ∀ x ∈ S, f x) (ho : ∀ x ∈ (P ∪ Q) \ S, ¬f x) :
    Principal (P ∪ Q) S f D := by
  have he : P ∩ S ∪ Q ∩ S = S := by
    rw [←union_inter_distrib_right,inter_eq_right.mpr hs]
  have hc := supply hd hn hm inter_subset_left inter_subset_left ha hb hf (by rwa [he]) (by rwa [he])
  have h := hc.orbits hd (small_enough hd hn) hp hq (by rw [he]) (by rw [he]) ha hb hm
  rw [he] at h
  exact ⟨hf,hs,hu,ho,h⟩

theorem joint (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hm : (crossCodes P Q).card ≤ D*n)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hl : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7) :
    ∃ (F : PlaneMap) (f : ℂ → Prop) (S : Finset ℂ), Principal ((P ∪ Q).image F) S f D := by
  obtain ⟨A,hA,B,hB,ha,hb,hg,he⟩ := common hd hn hp hq hm hs hv hl
  have h₀ := small_enough hd hn
  have h₁ := Nat.one_le_pow 2 D (by omega)
  have h₂ : 5 ≤ (A ∪ B).card := (show 5 ≤ A.card by omega).trans (card_le_card subset_union_left)
  obtain ⟨F,f,S,hf,hS,hsub,hu,ho⟩ := standard_core hg (union_subset_union hA hB) he h₂
  refine ⟨F,f,S,?_⟩
  rw [image_union] at hS hsub ho ⊢
  refine saturated hd hn (by rwa [card_image_of_injective _ F.injective])
    (by rwa [card_image_of_injective _ F.injective]) (by rwa [affine_cross]) hS ?_ ?_ hf hu ho
  · rw [←card_image_of_injective A F.injective] at ha
    exact ha.trans (Nat.mul_le_mul_left _ (card_le_card
      (subset_inter (image_mono F hA) (subset_union_left.trans hsub))))
  rw [←card_image_of_injective B F.injective] at hb
  exact hb.trans (Nat.mul_le_mul_left _ (card_le_card
    (subset_inter (image_mono F hB) (subset_union_right.trans hsub))))

end Duo

end Directions
