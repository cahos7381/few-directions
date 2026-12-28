module

public import Directions.Occupancy.SmallAxis
public import Directions.Occupancy.GridOpposite
public import Directions.Occupancy.TwoRecurrences

/-!
# A single off-centre point forces a regular polygon at a linear direction bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid
open scoped Pointwise

variable {P A : Finset ℂ} {p : ℂ} {k r : ℕ}

theorem circle_family_of_hits {T : Finset ℂ} (hin : Set.InjOn (fan p) ↑T)
    (hu : ∀ x ∈ A, ‖x‖ = 1) (hp' : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hT : T ⊆ A) (hf : ∀ x ∈ T, fan p x ∈ codes A) (hr : r+3 ≤ T.card)
    (hk : ∀ S : Finset ℂˣ, coords S = A → (S*S).card^2 ≤ k * S.card^2) :
    ∃ B : Finset ℂ, 0 < B.card ∧ B.card ≤ A.card ∧
    ∃ U V : Finset ℝ, U.card ≤ (codes A).card ∧ V.card ≤ k*B.card ∧
      Family (A ×ˢ B) (rotated p) U V r := by
  have hpa : p ∉ A := fun h => ho (hu _ h)
  obtain ⟨S,rfl⟩ := exists_lift hu
  have ha : 0 < S.card := by
    have := card_le_card hT
    rw [card_coords] at this
    omega
  obtain ⟨W,hW,hw,he⟩ := small_axis (card_pos.mp ha) (hk S rfl)
  let U := (codes (coords S)).image (-·)
  let V := (coords (W*(S*S))).image (-·)
  have hB := coords_mono hW
  refine ⟨coords W,by rw [card_coords];exact card_pos.mpr hw,card_le_card hB,
    U.image chart,V.image chart,card_image_le.trans card_image_le,
    card_image_le.trans (card_image_le.trans (by rw [card_coords,card_coords];exact he)),
    ⟨?_,?_,?_⟩⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    have ht : T.erase i.1 ⊆ coords S := (erase_subset ..).trans hT
    have hn : p ∉ T.erase i.1 := fun h => hpa (ht h)
    have hb : T.card ≤ (T.erase i.1).card+1 := by
      by_cases h : i.1 ∈ T
      · exact (card_erase_add_one h).symm.le
      rw [erase_eq_of_notMem h];omega
    apply circleRatio_hits (T := T.erase i.1) (by omega) (hu _ h₁) (hu _ (hB h₂))
      (fun _ hx => hu _ (ht hx)) hn (hin.mono (coe_subset.mpr (erase_subset ..)))
    · intro t hx
      refine mem_image.mpr ⟨_,code_sub_mem h₁ (ht hx) (mem_erase.mp hx).1.symm,?_⟩
      rw [code_chord (hu _ h₁) (hu _ (ht hx)) (mem_erase.mp hx).1.symm,neg_neg]
    intro t hx
    have hm := hf t (mem_erase.mp hx).2
    rw [codes_units hu] at hm
    obtain ⟨u,hu',he'⟩ := mem_image.mp h₂
    obtain ⟨y,hy,he''⟩ := mem_image.mp hm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [←he',←he'',mul_neg]
    exact mem_image_of_mem _ (mem_coords.mpr (mul_mem_mul hu' (restricted_subset _ hv)))
  · exact fun _ _ _ h => circle h
  intro a b hn J hJ h
  exact two_per_pair hp' ho hu a b hn J (hJ.trans (product_subset_product (Subset.refl _) hB)) h

theorem circle_family (hg : General P) (hs : A ⊆ P) (hu : ∀ x ∈ A, ‖x‖ = 1)
    (hp : p ∈ P) (hp' : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hr : (codes P).card+r+3 ≤ A.card+(codes A).card)
    (hk : ∀ S : Finset ℂˣ, coords S = A → (S*S).card^2 ≤ k * S.card^2) :
    ∃ B : Finset ℂ, 0 < B.card ∧ B.card ≤ A.card ∧
    ∃ U V : Finset ℝ, U.card ≤ (codes A).card ∧ V.card ≤ k*B.card ∧
      Family (A ×ˢ B) (rotated p) U V r := by
  have hpa : p ∉ A := fun h => ho (hu _ h)
  obtain ⟨T,hT,hc,hf⟩ := hg.fan_overlap hp hs hpa
  exact circle_family_of_hits (hg.fan_injective hp (hT.trans hs) (fun h => hpa (hT h)))
    hu hp' ho hT hf (by omega) hk

theorem small_chords (hg : General P) (hs : A ⊆ P) (hu : ∀ x ∈ A, ‖x‖ = 1)
    (hp : p ∈ P) (hp' : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (ha : 55000 ≤ A.card) (hm : 1000*(codes P).card ≤ 2174*A.card) :
    2*(codes A).card < 3*A.card := by
  by_contra! hl
  have ht := card_le_card (codes_mono hs)
  let r := A.card+(codes A).card-(codes P).card-3
  have hr : (codes P).card+r+3 ≤ A.card+(codes A).card := by unfold r;omega
  have hr' : A.card+(codes A).card ≤ (codes P).card+r+3 := by unfold r;omega
  have h₁ (S : Finset ℂˣ) (he : coords S = A) : S.card = A.card :=
    (card_coords S).symm.trans (congrArg card he)
  have h₂ (S : Finset ℂˣ) (he : coords S = A) : (restricted S).card = (codes A).card := by
    rw [←he];exact (card_codes_units (he.symm ▸ hu)).symm
  by_cases h : (codes A).card+5 < 2*A.card
  · have hv (S : Finset ℂˣ) (he : coords S = A) : (S*S).card = (codes A).card := by
      rw [Moments.no_missing (f := Units.coeHom ℂ) Units.val_injective square_bound_units
        (by rwa [h₁ S he,h₂ S he]),h₂ S he]
    by_cases hh : 1000*(codes A).card ≤ 1700*A.card
    · have hk (S : Finset ℂˣ) (he : coords S = A) : (S*S).card^2 ≤ 3*S.card^2 := by
        rw [hv S he,h₁ S he]
        have := Nat.pow_le_pow_left hh 2
        rw [mul_pow,mul_pow] at this
        omega
      obtain ⟨B,hb,hb',U,V,hU,hV,hF⟩ := circle_family hg hs hu hp hp' ho hr hk
      exact hF.low (card_product A B) ha hb hb' (by omega) hV (by omega)
    have hk (S : Finset ℂˣ) (he : coords S = A) : (S*S).card^2 ≤ 4*S.card^2 := by
      rw [hv S he,h₁ S he]
      have := Nat.pow_le_pow_left (by omega : (codes A).card ≤ 2*A.card) 2
      rwa [mul_pow] at this
    obtain ⟨B,hb,hb',U,V,hU,hV,hF⟩ := circle_family hg hs hu hp hp' ho hr hk
    exact hF.mid (card_product A B) ha hb hb' (by omega) hV (by omega)
  have hk (S : Finset ℂˣ) (he : coords S = A) : (S*S).card^2 ≤ 11*S.card^2 := by
    have := h₁ S he
    have hs := full_card_le S
    rw [h₁ S he,h₂ S he] at hs
    have := Nat.pow_le_pow_left (by omega : 1000*(S*S).card ≤ 3174*S.card) 2
    rw [mul_pow,mul_pow] at this
    omega
  obtain ⟨B,hb,hb',U,V,hU,hV,hF⟩ := circle_family hg hs hu hp hp' ho hr hk
  exact hF.high (card_product A B) ha hb hb' (by omega) hV (by omega)


theorem only_two (hg : General P) (h1 : 1 ∈ onCircle P) (hn : 55000 ≤ (onCircle P).card)
    (hm : 1000*(codes P).card ≤ 2174*(onCircle P).card)
    (hp : p ∈ P) (hp0 : p ≠ 0) (hp' : ‖p‖ ≠ 1) :
    ∃ h, 0 < h ∧ OneLayer (onCircle P) h ∧ 2*h < 3*(onCircle P).card ∧
      P \ onCircle P ⊆ {0,p,-p} := by
  have hs : onCircle P ⊆ P := filter_subset ..
  have hu := onCircle_unit P
  have hc := small_chords hg hs hu hp hp0 hp' hn hm
  obtain ⟨h,hh,ha | ⟨g,ha⟩⟩ := circle_structure hu h1
    (by unfold productThreshold; omega) (by omega)
  · rw [ha.card hh] at hc
    refine ⟨h,hh,ha,hc,?_⟩
    intro q hq
    obtain ⟨hq,hne⟩ := mem_sdiff.mp hq
    rw [mem_insert,mem_insert,mem_singleton]
    by_cases he : q = 0
    · exact Or.inl he
    have hq' : ‖q‖ ≠ 1 := fun he => hne (mem_filter.mpr ⟨hq,he⟩)
    exact Or.inr (opposite hg hs hq hp he hp0 hq' hp' hh ha (Or.inr ⟨by omega,hm⟩))
  · have := ha.size hh (unit_ne (hu _ ha.mem))
    rw [ha.card] at hc
    omega

end Strips

end Directions
