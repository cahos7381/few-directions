module

public import Directions.Occupancy.Fan
public import Directions.Occupancy.Circle

/-!
# Excluding points off a structured circle, except the centre

If p is off the circle, many directions from p to the circle belong to the
chord set. The h² pairs of rotations of the input and output give that many
distinct rational graphs unless p=0. The linear grid bound then forces h to
be bounded by an absolute constant.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Grid

variable {P A B X Y : Finset ℂ} {p u v g : ℂ} {h : ℕ}

def Invariant (h : ℕ) (A : Finset ℂ) : Prop :=
  ∀ u ∈ roots h, ∀ t ∈ A, u * t ∈ A

theorem invariant_roots (h0 : 0 < h) : Invariant h (roots h) :=
  fun _ hu _ ht => mul_mem_roots h0 hu ht

theorem invariant_layer (h0 : 0 < h) (c : ℂ) : Invariant h (layer h c) := by
  intro u hu t ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  rw [mul_left_comm]
  exact mem_image_of_mem _ (mul_mem_roots h0 hu hs)

theorem Invariant.union (ha : Invariant h A) (hb : Invariant h B) : Invariant h (A ∪ B) :=
  fun u hu t ht => (mem_union.mp ht).elim
    (fun h1 => mem_union_left _ (ha u hu t h1)) (fun h2 => mem_union_right _ (hb u hu t h2))

theorem invariant_cover (hu : ∀ t ∈ A, ‖t‖ = 1) (h0 : 0 < h)
    (hc : OneLayer A h ∨ ∃ g, TwoLayers A h g) :
    ∃ X, A ⊆ X ∧ X.card ≤ 2 * h ∧ Invariant h X ∧ Invariant h (codes A) := by
  rcases hc with hs | ⟨g, hs⟩
  · exact ⟨_, hs.sub, by rw [card_roots h0]; omega, invariant_roots h0,
      by rw [hs.dirs]; exact invariant_layer h0 _⟩
  · refine ⟨_, hs.sub, ?_, (invariant_roots h0).union (invariant_layer h0 _), ?_⟩
    · have hg := unit_ne (hu _ hs.mem)
      rw [card_union_of_disjoint (roots_disjoint_layer h0 hg hs.nontrivial),
        card_roots h0, card_layer h0 hg, two_mul]
    · rw [hs.dirs]
      exact ((invariant_layer h0 _).union (invariant_layer h0 _)).union (invariant_layer h0 _)

def turns (h : ℕ) (p : ℂ) :=
  (roots h ×ˢ roots h).image fun q => circleRatio q.1 q.2 p

theorem turns_card (h0 : 0 < h) (hp : p ≠ 0) : (turns h p).card = h * h := by
  unfold turns
  rw [card_image_of_injOn, card_product, card_roots h0]
  rintro ⟨u, v⟩ hm ⟨u', v'⟩ hm' he
  obtain ⟨hu, hv⟩ := mem_product.mp hm
  obtain ⟨_, hv'⟩ := mem_product.mp hm'
  have hn := unit_ne (roots_unit h0 hu)
  have heu : u = u' :=
    mul_right_cancel₀ hp (show u * p = u' * p from congrArg Ratio.a he)
  subst u'
  have hev : u ^ 2 / v = u ^ 2 / v' := congrArg Ratio.b he
  rw [div_eq_div_iff (unit_ne (roots_unit h0 hv)) (unit_ne (roots_unit h0 hv'))] at hev
  exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero 2 hn) hev.symm)

theorem turns_good (h0 : 0 < h) (hp : ‖p‖ ≠ 1) : ∀ f ∈ turns h p, f.Good := by
  intro f hf
  obtain ⟨⟨u, v⟩, hm, rfl⟩ := mem_image.mp hf
  obtain ⟨hu, hv⟩ := mem_product.mp hm
  exact circleRatio_good (unit_ne (roots_unit h0 hu)) (unit_ne (roots_unit h0 hv)) hp

theorem turns_hits {s : ℕ} (hg : General P) (hp : p ∈ P) (hn : p ∉ A)
    (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1) (h0 : 0 < h)
    (hx : A ⊆ X) (hi : Invariant h X) (he : Invariant h (codes A))
    (hcount : (codes P).card + s + 2 ≤ A.card + (codes A).card) :
    ∀ f ∈ turns h p, Hits (Ratio.chartRel wrap f) (X.image chart)
      ((codes A).image chart) s := by
  obtain ⟨T, ht, hsize, hyv⟩ := hg.fan_overlap hp hs hn
  intro f hf
  obtain ⟨⟨u, v⟩, hm, rfl⟩ := mem_image.mp hf
  obtain ⟨hu', hv⟩ := mem_product.mp hm
  have ht' : p ∉ T := fun h => hn (ht h)
  exact circleRatio_hits (T := T) (by omega) (roots_unit h0 hu') (roots_unit h0 hv)
    (fun _ hh => hu _ (ht hh)) ht' (hg.fan_injective hp (ht.trans hs) ht')
    (fun _ hh => hi _ hu' _ (hx (ht hh))) (fun _ hh => he _ hv _ (hyv _ hh))

def circleThreshold : ℕ := max productThreshold (4 * Grid.constant 2048 + 2049)

theorem no_off_centre (hg : General P) (hs : A ⊆ P) (hu : ∀ t ∈ A, ‖t‖ = 1)
    (h1 : 1 ∈ A) (hn : circleThreshold ≤ A.card)
    (hm : 50 * (codes P).card ≤ 81 * A.card)
    (hp : p ∈ P) (hnu : ‖p‖ ≠ 1) : p = 0 := by
  by_contra hp0
  have hpa : p ∉ A := fun h => hnu (hu _ h)
  obtain ⟨hn1, hn2⟩ := max_le_iff.mp hn
  have hle := card_le_card (codes_mono hs)
  obtain ⟨h, h0, hc⟩ := circle_structure hu h1 hn1 (by omega)
  obtain ⟨ha, he, _⟩ := circle_size_lower hu h0 hc
  have hh : h ≤ (codes A).card := by
    rcases hc with hc | ⟨_, hc⟩
    · exact (hc.card h0).ge
    · rw [hc.card]; omega
  obtain ⟨X, hx, hX, hi, hinv⟩ := invariant_cover hu h0 hc
  let s := A.card / 256
  have hs8 : 8 ≤ s := by unfold s; omega
  have hx' : (X.image chart).card ≤ 2048 * s :=
    card_image_le.trans (by unfold s; omega)
  have hy' : ((codes A).image chart).card ≤ 2048 * s :=
    card_image_le.trans (by unfold s; omega)
  have hcount : (codes P).card + 32 * s + 2 ≤ A.card + (codes A).card := by
    unfold s; omega
  have hbound := family_bound (by decide : 0 < 2048) hs8 hx' hy'
    (turns_hits hg hp hpa hs hu h0 hx hi hinv hcount)
    (fun f _ => Ratio.complex_orderable f) (Ratio.chart_rigid wrap_injective (turns_good h0 hnu))
  rw [turns_card h0 hp0] at hbound
  have hle' : s ≤ 2 * h := (Nat.div_le_self _ _).trans ha
  have hh' : h ≤ 2 * Grid.constant 2048 := by
    apply Nat.le_of_mul_le_mul_right _ h0
    exact hbound.trans ((Nat.mul_le_mul_left _ hle').trans_eq (by ring))
  omega

end Directions
