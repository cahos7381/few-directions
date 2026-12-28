module

public import Directions.Occupancy.Quartet
public import Directions.Occupancy.Shapes

/-!
# Exactly two affine classes of the full four-polygon models

Inversion of x merely rotates the quartet. For a fixed square root of i,
the two signs give different classes. A phase triple with successive
ratio x distinguishes them, in either orientation.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Phase

open Symmetry

variable {S T : Finset ℂ} {x y z c : ℂ} {h : ℕ} {F : PlaneMap}

theorem rotate_figure (hh : 0 < h) (hc : c ≠ 0) :
    affineClass (figure h S) = affineClass (figure h (scale c S)) := by
  obtain ⟨z, hz⟩ := root_exists hh hc
  have hn : z ≠ 0 := fun he => hc (by rw [← hz, he, zero_pow hh.ne'])
  apply affineClass_eq_iff.mpr
  refine ⟨rotation z, ?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    rw [rotation_apply hn, mem_figure hh, mul_pow, hz]
    exact ((mem_figure hh).mp ha).imp (fun he => by rw [he, mul_zero])
      (fun he => mem_image_of_mem _ he)
  intro ht
  refine mem_image.mpr ⟨t/z, ?_, by rw [rotation_apply hn, mul_div_cancel₀ _ hn]⟩
  rw [mem_figure hh, div_pow, hz]
  rcases (mem_figure hh).mp ht with h | h
  · exact Or.inl (by rw [h, zero_div])
  obtain ⟨a, ha, he⟩ := mem_image.mp h
  exact Or.inr (by rwa [← he, mul_div_cancel_left₀ _ hc])

theorem inverse_quartet (hx : x ≠ 0) : scale x⁻¹ (quartet x) = quartet x⁻¹ := by
  unfold scale quartet
  simp only [image_insert, image_singleton, mul_one, inv_mul_cancel₀ hx,
    mul_left_comm x⁻¹ I x, mul_comm x⁻¹ I]
  ext z
  simp only [mem_insert, mem_singleton]
  tauto

theorem class_pair (hh : 0 < h) (hy : Eighth y) (hx : x ^ 2 = I) :
    affineClass (four h y) = affineClass (four h x) ∨
      affineClass (four h y) = affineClass (four h (-x)) := by
  have hel {z : ℂ} (hz : z^2 = I) : z = x ∨ z = -x :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans hx.symm)
  have hn := hy.apart.nz
  rcases hy with h | h'
  · rcases hel h with h | h
    · left; rw [h]
    · right; rw [h]
  have he : (y⁻¹)^2 = I := by
    rw [inv_pow, h']
    exact inv_eq_of_mul_eq_one_right (by rw [neg_mul, I_mul_I, neg_neg])
  have he' : affineClass (four h y) = affineClass (four h y⁻¹) := by
    unfold four
    rw [rotate_figure (S := quartet y) hh (inv_ne_zero hn), inverse_quartet hn]
  rcases hel he with he | he
  · left; rwa [he] at he'
  · right; rwa [he] at he'

theorem origin_fixed {P Q : Finset ℂ}
    (hi : SingleInterior P 0) (hj : SingleInterior Q 0) (hf : P.image F = Q) : F 0 = 0 := by
  by_contra hn
  apply hi.not_vertex
  rw [← vertex_iff F, hf]
  exact hj.vertex (by rw [← hf]; exact mem_image_of_mem _ hi.1) hn

theorem four_rigid (hh : 3 ≤ h) (he : Eighth x) (hf : F 0 = 0)
    (hu : ∀ z ∈ lift h (quartet x), ‖F z‖ = 1) :
    F = rotation (F 1) ∨ F = reflection (F 1) := by
  have hp : 0 < h := by omega
  have hcard := card_lift hp he.units
  rw [he.apart.card_four] at hcard
  exact orthogonal F hf (by omega) (he.units.lifted hp) hu

theorem phase_action (hh : 3 ≤ h) (ho : Odd h) (hx : Eighth x) (hy : Eighth y)
    (he : affineClass (four h x) = affineClass (four h y)) :
    ∃ c : ℂ, (∀ t ∈ quartet x, c*t ∈ quartet y) ∨
      (∀ t ∈ quartet x, c * conj t ∈ quartet y) := by
  obtain ⟨F, hf⟩ := affineClass_eq_iff.mp he
  have h₀ := origin_fixed (four_spec hh ho hx).2.2.1 (four_spec hh ho hy).2.2.1 hf
  have hn : F 1 ≠ 0 := h₀ ▸ F.injective.ne one_ne_zero
  have hs (z : ℂ) (hz : z ∈ lift h (quartet x)) : F z ∈ lift h (quartet y) := by
    have hm : F z ∈ four h y := hf ▸ mem_image_of_mem F (mem_insert_of_mem hz)
    have hv := unit_ne (hx.units.lifted ho.pos _ hz)
    exact (mem_insert.mp hm).resolve_left (fun he => hv (F.injective (he.trans h₀.symm)))
  have hm := four_rigid hh hx h₀ (fun z hz => hy.units.lifted ho.pos _ (hs z hz))
  refine ⟨F 1 ^ h, ?_⟩
  rcases hm with hm | hm
  · left
    intro t ht
    obtain ⟨z, rfl⟩ := root_exists ho.pos (unit_ne (hx.units t ht))
    have ht := hs z ((mem_lift ho.pos).mpr ht)
    rw [mem_lift ho.pos] at ht
    nth_rw 1 [hm] at ht
    rwa [rotation_apply hn, mul_pow] at ht
  · right
    intro t ht
    obtain ⟨z, rfl⟩ := root_exists ho.pos (unit_ne (hx.units t ht))
    have ht := hs z ((mem_lift ho.pos).mpr ht)
    rw [mem_lift ho.pos] at ht
    nth_rw 1 [hm] at ht
    rwa [reflection_apply hn, mul_pow, ← map_pow (starRingEnd ℂ)] at ht

theorem no_triple (hx : x^2 = I) (hc : c ∈ quartet (-x))
    (hc' : c*x ∈ quartet (-x)) (hc'' : c*I ∈ quartet (-x)) : False := by
  have he : Eighth x := Or.inl hx
  have ha := he.neg.free
  have hn : x ∉ quartet (-x) := by simpa using ha _ (has_x (-x))
  rcases mem_quartet.mp hc with h | h | h | h
  · exact hn (by rwa [h, one_mul] at hc')
  · exact ha _ (has_one _) (by rwa [h, I_mul_I] at hc'')
  · exact ha _ (has_I _) (by rwa [h, neg_mul, ← pow_two, hx] at hc')
  · exact hn (by rwa [h, mul_right_comm, I_mul_I, neg_one_mul, neg_neg] at hc'')

theorem two_classes (hh : 3 ≤ h) (ho : Odd h) (hx : x ^ 2 = I) :
    affineClass (four h x) ≠ affineClass (four h (-x)) := by
  intro he
  have hu : Eighth x := Or.inl hx
  obtain ⟨c, hm | hm⟩ := phase_action hh ho hu hu.neg he
  · exact no_triple hx (by simpa using hm _ (has_one x)) (hm _ (has_x x)) (hm _ (has_I x))
  · have hc : c*(-I) ∈ quartet (-x) := by simpa using hm _ (has_I x)
    have he : -I*x = conj x := by
      apply mul_left_cancel₀ hu.apart.nz
      rw [unit_conj hu.unit, mul_left_comm, ← pow_two, hx, neg_mul, I_mul_I, neg_neg]
    refine no_triple hx hc ?_ ?_
    · rw [mul_assoc, he]
      exact hm _ (has_x x)
    · rw [mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one]
      simpa using hm _ (has_one x)

theorem rim_power {k : ℕ} (ho : Odd k) (hz : z ∈ rim k) : z^(12*k) = 1 := by
  have h4 : (z^k)^4 = 1 := by
    rcases (mem_rim ho.pos).mp hz with he | he
    · rw [he, one_pow]
    rw [he, show 4 = 2*2 from rfl, pow_mul, rot_sq ho]
    norm_num
  rw [show 12*k = k*4*3 by ring, pow_mul, pow_mul, h4, one_pow]

theorem no_double (hh : 3 ≤ h) (ho : Odd h) (he : Eighth x) {k : ℕ} (hk : Odd k)
    (hl : 3*k = 7*h) (h₀ : F 0 = 0) (hs : (four h x).image F ⊆ model k) : False := by
  have hf (t : ℂ) (ht : t ∈ lift h (quartet x)) : F t ∈ rim k := by
    have hne := unit_ne (he.units.lifted ho.pos _ ht)
    exact (mem_insert.mp (hs (mem_image_of_mem F (mem_insert_of_mem ht)))).resolve_left
      (fun he => hne (F.injective (he.trans h₀.symm)))
  have hor := four_rigid hh he h₀ (fun z hz => rim_unit hk.pos (hf _ hz))
  have hn : F 1 ≠ 0 := h₀ ▸ F.injective.ne one_ne_zero
  have h1 : (F 1) ^ (12*k) = 1 :=
    rim_power hk (hf _ ((mem_lift ho.pos).mpr (by rw [one_pow]; exact has_one x)))
  obtain ⟨z, hz⟩ := root_exists ho.pos he.apart.nz
  have h2 : (F z) ^ (12*k) = 1 :=
    rim_power hk (hf _ ((mem_lift ho.pos).mpr (by rw [hz]; exact has_x x)))
  have h3 : z ^ (12*k) = -1 := by
    rw [show 12*k = h*4*7 by omega, pow_mul, pow_mul, hz, he.fourth]
    norm_num
  rcases hor with hor | hor
  · nth_rw 1 [hor] at h2
    rw [rotation_apply hn, mul_pow, h1, h3] at h2
    norm_num at h2
  · nth_rw 1 [hor] at h2
    rw [reflection_apply hn, mul_pow, h1, ← map_pow (starRingEnd ℂ), h3] at h2
    norm_num at h2

theorem class_not_deletion (hh : 3 ≤ h) (ho : Odd h) (he : Eighth x) {k : ℕ} (hk : Odd k)
    (hl : 3*k = 7*h) {D : Finset ℂ} (hd : D ⊆ rim k) (ht : 2*D.card < k) :
    affineClass (four h x) ≠ shapeOf k D := by
  intro heq
  obtain ⟨F, hf⟩ := affineClass_eq_iff.mp heq
  have hi := (four_spec hh ho he).2.2.1
  have hj := (deletion_admissible (by omega) hk hd ht).2.1
  exact no_double hh ho he hk hl (origin_fixed hi hj hf)
    (by rw [hf]; exact deletion_subset _ _)

end Phase

end Directions
