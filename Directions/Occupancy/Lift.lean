module

public import Directions.Occupancy.SevenQuarters

/-!
# Lifting a finite set of phases to regular polygons

Every phase is replaced by all h complex h-th roots. The lifted circle
set realizes all products by distinct factors for h ≥ 3. This lets us
count directions by a finite product computation on the phases.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {h : ℕ} {S T : Finset ℂ} {x y z : ℂ}

def lift (h : ℕ) (S : Finset ℂ) : Finset ℂ := S.biUnion (fun z : ℂ => Polynomial.nthRootsFinset h z)

def figure (h : ℕ) (S : Finset ℂ) := insert 0 (lift h S)

def UnitSet (S : Finset ℂ) : Prop := ∀ z ∈ S, ‖z‖ = 1

theorem UnitSet.prod (hu : UnitSet S) (hv : UnitSet T) : UnitSet (S*T) := by
  intro w hw
  obtain ⟨u, hu', v, hv', rfl⟩ := mem_mul.mp hw
  rw [norm_mul, hu _ hu', hv _ hv', one_mul]

theorem UnitSet.lifted (hu : UnitSet S) (hh : 0 < h) : UnitSet (lift h S) := by
  intro z hz
  obtain ⟨w, hw, he⟩ := mem_biUnion.mp hz
  rw [Polynomial.mem_nthRootsFinset hh] at he
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one hh.ne').mp
    (by rw [← norm_pow, he, hu _ hw, one_pow])

theorem mem_lift (hh : 0 < h) : z ∈ lift h S ↔ z^h ∈ S := by
  simp only [lift, mem_biUnion, Polynomial.mem_nthRootsFinset hh]
  exact ⟨fun ⟨y, hy, he⟩ => he.symm ▸ hy, fun hz => ⟨_, hz, rfl⟩⟩

theorem mem_figure (hh : 0 < h) : z ∈ figure h S ↔ z = 0 ∨ z^h ∈ S := by
  rw [figure, mem_insert, mem_lift hh]

theorem root_exists (hh : 0 < h) (hx : x ≠ 0) : ∃ z : ℂ, z^h = x := by
  refine ⟨exp (log x / h), ?_⟩
  rw [← exp_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hh.ne'), exp_log hx]

theorem root_card (hh : 0 < h) (hx : x ≠ 0) :
    (Polynomial.nthRootsFinset h x).card = h := by
  obtain ⟨y, rfl⟩ := root_exists hh hx
  have hy : y ≠ 0 := fun he => hx (by rw [he, zero_pow hh.ne'])
  have he : Polynomial.nthRootsFinset h (y^h) = layer h y := by
    ext t
    rw [Polynomial.mem_nthRootsFinset hh, mem_layer hh hy]
  rw [he, card_layer hh hy]

theorem card_lift (hh : 0 < h) (hu : UnitSet S) :
    (lift h S).card = S.card * h := by
  have hd : (S : Set ℂ).PairwiseDisjoint (fun z : ℂ => Polynomial.nthRootsFinset h z) := by
    intro x _ y _ hne
    refine disjoint_left.mpr fun z hx hy => hne ?_
    rw [Polynomial.mem_nthRootsFinset hh] at hx hy
    exact hx.symm.trans hy
  rw [lift, card_biUnion hd]
  exact sum_const_nat (fun x hx => root_card hh (unit_ne (hu _ hx)))

theorem card_figure (hh : 0 < h) (hu : UnitSet S) :
    (figure h S).card = S.card * h + 1 := by
  rw [figure, card_insert_of_notMem (by intro he; exact unit_ne (hu.lifted hh _ he) rfl),
    card_lift hh hu]

theorem general_figure (ho : Odd h) (hu : UnitSet S) (ha : AntipodeFree S) :
    General (figure h S) := by
  apply general_insert_zero (hu.lifted ho.pos)
  intro z hz hn
  rw [mem_lift ho.pos, ho.neg_pow] at hn
  exact ha _ ((mem_lift ho.pos).mp hz) hn

theorem interior_figure (hh : 3 ≤ h) (hu : UnitSet S) (hs : 1 ∈ S) :
    SingleInterior (figure h S) 0 := by
  have hp : 0 < h := by omega
  refine singleInterior_of_roots hh (fun t ht => ?_) (mem_insert_self ..) ?_
  · rw [mem_figure hp, (mem_roots hp).mp ht]
    exact Or.inr hs
  · intro t ht hn
    exact hu.lifted hp t ((mem_insert.mp ht).resolve_left hn)

theorem root_avoiding (hh : 3 ≤ h) (hx : x ≠ 0) (d : ℂ) :
    ∃ z : ℂ, z^h = x ∧ z^2 ≠ d := by
  have hp : 0 < h := by omega
  by_contra! he
  obtain ⟨u, hu⟩ := root_exists hp hx
  have hs : Polynomial.nthRootsFinset h x ⊆ {u, -u} := by
    intro v hv
    rw [Polynomial.mem_nthRootsFinset hp] at hv
    rw [mem_insert, mem_singleton, ← sq_eq_sq_iff_eq_or_eq_neg, he _ hu, he _ hv]
  have := (card_le_card hs).trans card_le_two
  rw [root_card hp hx] at this
  omega

theorem chords_lift (hh : 3 ≤ h) (hu : UnitSet S) :
    codes (lift h S) = (lift h (S*S)).image (-·) := by
  have hp : 0 < h := by omega
  have hl := hu.lifted hp
  ext d
  constructor
  · intro hd
    obtain ⟨x, hx, y, hy, hn, rfl⟩ := mem_codes.mp hd
    rw [code_chord (hl _ hx) (hl _ hy) hn]
    refine mem_image_of_mem _ ?_
    rw [mem_lift hp, mul_pow]
    exact mul_mem_mul ((mem_lift hp).mp hx) ((mem_lift hp).mp hy)
  · intro hd
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hd
    rw [mem_lift hp] at hw
    obtain ⟨x, hx, y, hy, he⟩ := mem_mul.mp hw
    obtain ⟨z, hz, hne⟩ := root_avoiding hh (unit_ne (hu x hx)) w
    have hn : z ≠ 0 := fun hh => unit_ne (hu x hx) (by rw [← hz, hh, zero_pow hp.ne'])
    have ht : z ∈ lift h S := (mem_lift hp).mpr (hz.symm ▸ hx)
    have hv : w/z ∈ lift h S := by
      rw [mem_lift hp, div_pow, hz, ← he, mul_div_cancel_left₀ _ (unit_ne (hu x hx))]
      exact hy
    have hdiff : z ≠ w/z := fun h => hne (by rw [pow_two, ← (eq_div_iff hn).mp h])
    have := code_sub_mem ht hv hdiff
    rwa [code_chord (hl _ ht) (hl _ hv) hdiff, mul_div_cancel₀ _ hn] at this

theorem codes_figure (hh : 3 ≤ h) (ho : Odd h) (hu : UnitSet S) (hc : Covered S) :
    codes (figure h S) = (lift h (S*S)).image (-·) := by
  rw [figure, codes_centre (hu.lifted ho.pos), chords_lift hh hu]
  exact union_eq_left.mpr (image_subset_iff.mpr fun z hz =>
    mem_image.mpr ⟨-(z^2), (mem_lift ho.pos).mpr (by
      rw [ho.neg_pow, ← pow_mul, mul_comm 2 h, pow_mul]
      exact hc _ ((mem_lift ho.pos).mp hz)), neg_neg _⟩)

theorem lines_figure (hh : 3 ≤ h) (ho : Odd h) (hu : UnitSet S) (hc : Covered S) :
    (lines (figure h S)).card = (S*S).card * h := by
  rw [card_lines, codes_figure hh ho hu hc, card_image_of_injective _ neg_injective,
    card_lift ho.pos (hu.prod hu)]

end Phase

end Directions
