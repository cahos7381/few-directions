module

public import Directions.Occupancy.OrderCore

/-!
# Equality in the mixed positive product bound

For equal-sized positive sets S and T, if their products occupy only
|S|+|T|−1 values, the fans based at the minima coincide. Indeed, the
larger of their two maxima has a further |S|−1 products above it.
Comparing within-branch products then removes the scaling freedom.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {S T : Finset ℂ} {u v : ℂ → ℝ} {D R B : Finset ℝ} {x y : ℂ}

theorem low_part (hu : Set.InjOn u ↑S)
    (hv : 0 < v y) (hx : x ∈ S) (hl : ∀ a ∈ S, u x ≤ u a)
    (hf : ∀ a ∈ S, u a*v y ∈ D) (hb : B ⊆ D) (ht : ∀ b ∈ B, b ≤ u x*v y) :
    B.card + S.card ≤ D.card+1 := by
  let F := fun a => u a*v y
  have he : Set.InjOn F ↑(S.erase x) :=
    fun _ ha _ hb h => hu (mem_erase.mp ha).2 (mem_erase.mp hb).2 (mul_right_cancel₀ hv.ne' h)
  have hd : Disjoint B ((S.erase x).image F) := by
    refine disjoint_left.mpr ?_
    intro b h h'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    obtain ⟨hn,ha⟩ := mem_erase.mp ha
    have hl' := (hl a ha).lt_of_ne (fun he => hn (hu ha hx he.symm))
    exact (mul_lt_mul_of_pos_right hl' hv).not_ge (ht _ h)
  have hc := card_le_card (union_subset hb (show (S.erase x).image F ⊆ D from
    image_subset_iff.mpr (fun a ha => hf a (mem_erase.mp ha).2)))
  rw [card_union_of_disjoint hd,card_image_of_injOn he,card_erase_of_mem hx] at hc
  omega

theorem min_fans (hs : S.Nonempty) (ht : T.Nonempty) (he : S.card = T.card)
    (hu : Set.InjOn u ↑S) (hv : Set.InjOn v ↑T)
    (hpu : ∀ a ∈ S, 0 < u a) (hpv : ∀ b ∈ T, 0 < v b)
    (hm : ∀ a ∈ S, ∀ b ∈ T, u a * v b ∈ D) (hd : D.card+1 ≤ S.card+T.card)
    (hx : x ∈ S) (hl : ∀ a ∈ S, u x ≤ u a)
    (hy : y ∈ T) (hk : ∀ b ∈ T, v y ≤ v b) :
    S.image (fun a => u a*v y) = T.image (fun b => u x*v b) := by
  let B := S.image (fun a => u a*v y) ∪ T.image (fun b => u x*v b)
  have hb : B ⊆ D := union_subset (image_subset_iff.mpr (fun a ha => hm a ha y hy))
    (image_subset_iff.mpr (hm x hx))
  obtain ⟨s,hs',hmax⟩ := S.exists_max_image u hs
  obtain ⟨t,ht',hmax'⟩ := T.exists_max_image v ht
  have bound (b : ℝ) (hb : b ∈ B) : b ≤ u s*v y ∨ b ≤ u x*v t := by
    rcases mem_union.mp hb with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact Or.inl (mul_le_mul_of_nonneg_right (hmax a ha) (hpv _ hy).le)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact Or.inr (mul_le_mul_of_nonneg_left (hmax' a ha) (hpu _ hx).le)
  have hc : B.card ≤ S.card := by
    rcases le_total (u s*v y) (u x*v t) with hh|hh
    · have := low_part hu (hpv t ht') hx hl (fun a ha => hm a ha t ht') hb
        (fun b h => (bound b h).elim (fun he => he.trans hh) id)
      omega
    have := low_part hv (hpu s hs') hy hk
      (fun b h => by rw [mul_comm]; exact hm s hs' b h) hb (by
        intro b h
        rw [mul_comm]
        exact (bound b h).elim id (fun he => he.trans hh))
    omega
  have hS : Set.InjOn (fun a => u a*v y) ↑S :=
    fun _ ha _ hb h => hu ha hb (mul_right_cancel₀ (hpv y hy).ne' h)
  have hT : Set.InjOn (fun b => u x*v b) ↑T :=
    fun _ ha _ hb h => hv ha hb (mul_left_cancel₀ (hpu x hx).ne' h)
  exact (eq_of_subset_of_card_le (show S.image (fun a => u a*v y) ⊆ B from subset_union_left ..)
    (by rwa [card_image_of_injOn hS])).trans
    (eq_of_subset_of_card_le (show T.image (fun b => u x*v b) ⊆ B from subset_union_right ..)
      (by rwa [card_image_of_injOn hT,← he])).symm

theorem all_restricted (hu : Set.InjOn u ↑S) (hpu : ∀ a ∈ S, 0 < u a)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a*u b ∈ R) (hc : R.card + 3 ≤ 2*S.card)
    {d : ℝ} (hd : d ∈ R) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ u a*u b = d := by
  by_contra! hn
  have := ordered_restricted (D := R.erase d) (op := (· * ·)) hu
    (fun a ha _ _ h => mul_lt_mul_of_pos_left h (hpu a ha)) mul_comm (fun a ha b hb he =>
      mem_erase.mpr ⟨hn a ha b hb he,hm a ha b hb he⟩)
  have := card_erase_of_mem hd
  have := card_pos.mpr ⟨d,hd⟩
  omega

theorem scale_le (hu : Set.InjOn u ↑S) (hpu : ∀ a ∈ S, 0 < u a)
    (hpv : ∀ b ∈ T, 0 < v b)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a*u b ∈ R)
    (ht : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → v a*v b ∈ R)
    (hr : R.Nonempty) (hc : R.card + 3 ≤ 2*S.card)
    (hx : x ∈ S) (hy : y ∈ T)
    (he : S.image (fun a => u a*v y) ⊆ T.image (fun b => u x*v b)) :
    u x ≤ v y := by
  by_contra! h
  have choose (a : ℂ) (ha : a ∈ S) : ∃ b ∈ T, u x*v b = u a*v y ∧ v b < u a := by
    obtain ⟨b,hb,he⟩ := mem_image.mp (he (mem_image_of_mem _ ha))
    refine ⟨b,hb,he,(mul_lt_mul_iff_right₀ (hpu x hx)).mp ?_⟩
    rw [he,mul_comm (u x)]
    exact mul_lt_mul_of_pos_left h (hpu a ha)
  obtain ⟨d,hd,hmin⟩ := R.exists_min_image id hr
  obtain ⟨a,ha,b,hb,hn,rfl⟩ := all_restricted hu hpu hs hc hd
  obtain ⟨s,hs',has,hsa⟩ := choose a ha
  obtain ⟨t,ht',hbt,htb⟩ := choose b hb
  have hne : s ≠ t := by
    rintro rfl
    exact hn (hu ha hb (mul_right_cancel₀ (hpv _ hy).ne' (has.symm.trans hbt)))
  exact (mul_lt_mul_of_pos_right hsa (hpv _ ht') |>.trans
    (mul_lt_mul_of_pos_left htb (hpu _ ha))).not_ge (hmin _ (ht _ hs' _ ht' hne))


theorem same_parameters (hS : S.Nonempty) (hT : T.Nonempty) (he : S.card = T.card)
    (hu : Set.InjOn u ↑S) (hv : Set.InjOn v ↑T)
    (hpu : ∀ a ∈ S, 0 < u a) (hpv : ∀ b ∈ T, 0 < v b)
    (hm : ∀ a ∈ S, ∀ b ∈ T, u a*v b ∈ D) (hd : D.card+1 ≤ S.card+T.card)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u a*u b ∈ R)
    (ht : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → v a*v b ∈ R)
    (hr : R.Nonempty) (hc : R.card+3 ≤ 2*S.card) : S.image u = T.image v := by
  obtain ⟨x,hx,hl⟩ := S.exists_min_image u hS
  obtain ⟨y,hy,hk⟩ := T.exists_min_image v hT
  have h := min_fans hS hT he hu hv hpu hpv hm hd hx hl hy hk
  have hl' := scale_le hu hpu hpv hs ht hr hc hx hy h.subset
  have hr' := scale_le hv hpv hpu ht hs hr (by omega) hy hx (by
    simp only [mul_comm (v _) (u _)]
    exact h.symm.subset)
  rw [le_antisymm hl' hr'] at h
  apply image_injective (mul_right_injective₀ (hpv y hy).ne')
  rw [image_image,image_image]
  simpa only [Function.comp_def,mul_comm (u _) (v y)] using h

end Directions
