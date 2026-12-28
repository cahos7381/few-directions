module

public import Directions.Occupancy.Lift
public import Directions.Occupancy.GeometricIff

/-!
# Complete four-polygon constructions at equality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {x z : ℂ} {h : ℕ}

def Eighth (x : ℂ) : Prop := x^2 = I ∨ x^2 = -I

theorem Eighth.fourth (he : Eighth x) : x^4 = -1 := by
  rw [show 4 = 2*2 from rfl, pow_mul]
  rcases he with he | he
  · rw [he, I_sq]
  · rw [he, neg_sq, I_sq]

theorem Eighth.unit (he : Eighth x) : ‖x‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg x) zero_le_one (by decide : (4:ℕ) ≠ 0)).mp
  rw [← norm_pow, he.fourth, norm_neg, norm_one, one_pow]

theorem Eighth.apart (he : Eighth x) : Apart x := by
  have hf := he.fourth
  have hi : I^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, I_sq]; norm_num
  have hi' : (-I)^4 = 1 := by rw [(by decide : Even 4).neg_pow, hi]
  refine ⟨unit_ne he.unit, ?_, ?_, ?_, ?_⟩ <;> intro hn <;> rw [hn] at hf <;>
    norm_num [hi, hi'] at hf

theorem Eighth.neg (he : Eighth x) : Eighth (-x) := by
  unfold Eighth
  rw [neg_sq]
  exact he

theorem mem_quartet : z ∈ quartet x ↔ z = 1 ∨ z = I ∨ z = x ∨ z = I*x := by
  simp only [quartet, mem_insert, mem_singleton]

theorem has_one (x : ℂ) : 1 ∈ quartet x := mem_quartet.mpr (Or.inl rfl)
theorem has_I (x : ℂ) : I ∈ quartet x := mem_quartet.mpr (Or.inr (Or.inl rfl))
theorem has_x (x : ℂ) : x ∈ quartet x := mem_quartet.mpr (Or.inr (Or.inr (Or.inl rfl)))
theorem has_Ix (x : ℂ) : I*x ∈ quartet x := mem_quartet.mpr (Or.inr (Or.inr (Or.inr rfl)))

theorem Eighth.units (he : Eighth x) : UnitSet (quartet x) := by
  intro z hz
  rcases mem_quartet.mp hz with e | e | e | e <;> rw [e] <;> simp [he.unit]

theorem Eighth.free (he : Eighth x) : AntipodeFree (quartet x) := by
  have h := he.apart
  have hi : -I ≠ I := fun he => I_ne_zero (neg_eq_self.mp he)
  have hx : -x ≠ x := fun he => h.nz (neg_eq_self.mp he)
  have hix : -(I*x) ≠ I*x := fun he => mul_ne_zero I_ne_zero h.nz (neg_eq_self.mp he)
  have hn : I*x ≠ -I := by
    intro he
    exact h.neg_one (mul_left_cancel₀ I_ne_zero (by rw [he, mul_neg_one]))
  intro z hz
  rcases mem_quartet.mp hz with e | e | e | e <;> rw [e]
  · norm_num [mem_quartet, Ne.symm im_neg_one, Ne.symm h.neg_one, Ne.symm h.im_neg_one']
  · simp [mem_quartet, hi, Ne.symm h.neg_im, Ne.symm hn, show -I ≠ 1 from
      fun he => im_neg_one (neg_eq_iff_eq_neg.mp he)]
  · have hn' : -x ≠ I := fun he => h.neg_im (neg_eq_iff_eq_neg.mp he)
    have hn'' : -x ≠ 1 := fun he => h.neg_one (neg_eq_iff_eq_neg.mp he)
    simp [mem_quartet, hn', hn'', hx, Ne.symm h.im_neg_self]
  · rw [mem_quartet]
    exact fun h' => h'.elim (fun e => h.im_neg_one' (neg_eq_iff_eq_neg.mp e)) fun h' =>
      h'.elim (fun e => hn (neg_eq_iff_eq_neg.mp e)) fun h' =>
        h'.elim (fun e => h.im_neg_self (neg_eq_iff_eq_neg.mp e)) hix

theorem quartet_covered (x : ℂ) : Covered (quartet x) := by
  intro z hz
  rcases mem_quartet.mp hz with e | e | e | e <;> rw [e]
  · simpa [I_mul_I] using mul_mem_mul (has_I x) (has_I x)
  · simpa [I_sq] using mul_mem_mul (has_one x) (has_one x)
  · rw [show -(x^2) = (I*x)*(I*x) by rw [← pow_two, mul_pow, I_sq, neg_one_mul]]
    exact mul_mem_mul (has_Ix x) (has_Ix x)
  · rw [mul_pow, I_sq, neg_one_mul, neg_neg, pow_two]
    exact mul_mem_mul (has_x x) (has_x x)

theorem Eighth.products (he : Eighth x) : quartet x * quartet x = seven x := by
  refine Subset.antisymm ?_ (seven_sub (quartet_covered _) (has_one x) (has_I x)
    (has_x x) (has_Ix x))
  have him : I ∈ seven x := by
    rcases he with he | he <;> simp [seven, he]
  have hother : I*x^2 ∈ seven x := by
    rcases he with he | he <;> simp [seven, he, I_mul_I]
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hz
  have h₁ : x * (I*x) = I*x^2 := by ring
  have h₂ : I*x * x = I*x^2 := by ring
  have h₃ : I*x*I = -x := by rw [mul_right_comm, I_mul_I, neg_one_mul]
  have h₄ : I*x*(I*x) = -(x^2) := by rw [← pow_two, mul_pow, I_sq, neg_one_mul]
  have h₅ : I*(I*x) = -x := by rw [← mul_assoc, I_mul_I, neg_one_mul]
  rcases mem_quartet.mp ha with e | e | e | e <;>
    rcases mem_quartet.mp hb with f | f | f | f <;> rw [e, f] <;>
    simp -failIfUnchanged only [one_mul, mul_one, h₁, h₂, h₃, h₄, h₅, I_sq, mul_comm x I, ← pow_two] <;>
    first | exact him | exact hother | simp [seven]

def four (h : ℕ) (x : ℂ) := figure h (quartet x)

theorem mem_four (hh : 0 < h) : z ∈ four h x ↔ z = 0 ∨ z^h ∈ quartet x :=
  mem_figure hh

theorem four_spec (hh : 3 ≤ h) (ho : Odd h) (he : Eighth x) :
    (four h x).card = 4*h+1 ∧ General (four h x) ∧
      SingleInterior (four h x) 0 ∧ (lines (four h x)).card = 7*h := by
  refine ⟨?_, general_figure ho he.units he.free, interior_figure hh he.units (has_one x), ?_⟩
  · rw [four, card_figure ho.pos he.units, he.apart.card_four]
  · rw [four, lines_figure hh ho he.units (quartet_covered _), he.products, he.apart.card_seven]

end Phase

open Phase

variable {n m h : ℕ} {P : Finset ℂ} {p : ℂ} {x : ℂ}

theorem InFour.image (hq : InFour P p h) :
    ∃ (F : PlaneMap) (x : ℂ), F p = 0 ∧ Eighth x ∧ P.image F = four h x := by
  obtain ⟨F, x, hp, he, hs⟩ := hq.embedding
  exact ⟨F, x, hp, he, by ext z; rw [hs, mem_four hq.odd.pos]⟩

theorem four_embedding (hh : 3 ≤ h) (ho : Odd h) (he : Eighth x)
    (F : PlaneMap) (hf : F p = 0) (hs : P.image F = four h x) :
    General P ∧ SingleInterior P p ∧ (lines P).card = 7*h := by
  obtain ⟨_, hg, hi, hm⟩ := four_spec hh ho he
  rw [← hs] at hg hi hm
  exact ⟨by simpa using hg.image_affine F.symm,
    SingleInterior.of_affine F (by rwa [hf]), by rwa [card_lines_affine] at hm⟩

/-- Both alternatives are sufficient, including exactly at the endpoint. -/
theorem classification_closed_iff (hn : threshold ≤ P.card) (hm : 4*m ≤ 7*(P.card-1)) :
    (General P ∧ SingleInterior P p ∧ (lines P).card = m) ↔
    ((p ∈ P ∧ ∃ h : ℕ, Odd h ∧ m = 3*h ∧ ∃ F : PlaneMap, F p = 0 ∧ P.image F ⊆ model h) ∨
     (∃ h : ℕ, Odd h ∧ m = 7*h ∧ ∃ (F : PlaneMap) (x : ℂ),
       F p = 0 ∧ Eighth x ∧ P.image F = four h x)) := by
  have := threshold_ge
  constructor
  · rintro ⟨hg, hi, rfl⟩
    rcases classification_closed hn hg hi hm with ⟨h, hs⟩ | ⟨h, hs⟩
    · exact Or.inl ⟨hi.1, _, hs.odd, hs.directions, hs.embedding⟩
    · exact Or.inr ⟨_, hs.odd, hs.directions, hs.image⟩
  · rintro (⟨hp, h, ho, rfl, F, hf, hs⟩ | ⟨h, ho, rfl, F, x, hf, hx, hs⟩)
    · have hle := card_le_card hs
      rw [card_model ho.pos ho, card_image_of_injective _ F.injective] at hle
      exact dense_embedding ho hp (by omega) (by omega) F hf hs
    · have hc := card_figure ho.pos hx.units
      rw [hx.apart.card_four, ← show P.image F = figure h (quartet x) from hs,
        card_image_of_injective _ F.injective] at hc
      exact four_embedding (by omega) ho hx F hf hs

theorem at_endpoint (hn : threshold ≤ n) (hm : 4*m = 7*(n-1)) :
    m ∈ spectrum n ↔ n % 8 = 5 := by
  have := threshold_ge
  constructor
  · rintro ⟨P, p, rfl, hg, hi, rfl⟩
    rcases classification_closed hn hg hi hm.le with ⟨h, hs⟩ | ⟨h, hs⟩
    · obtain ⟨k, hk⟩ := hs.odd
      have := hs.directions
      omega
    · obtain ⟨k, hk⟩ := hs.odd
      have := hs.size
      omega
  · intro hr
    let h := (n-1)/4
    have ho : Odd h := ⟨n/8, by unfold h; omega⟩
    obtain ⟨z, hz⟩ := root_exists (by decide : 0 < 2) I_ne_zero
    obtain ⟨hc, hg, hi, hl⟩ := four_spec (show 3 ≤ h by unfold h; omega) ho (x := z)
      (Or.inl hz)
    exact ⟨_, 0, by unfold h at *; omega, hg, hi, by unfold h at *; omega⟩

theorem spectrum_closed_iff (hn : threshold ≤ n) (hm : 4*m ≤ 7*(n-1)) :
    m ∈ spectrum n ↔ (∃ k : ℕ, m = 6*(n/4) + 3 + 6*k) ∨
      (4*m = 7*(n-1) ∧ n % 8 = 5) := by
  have := threshold_ge
  rcases hm.eq_or_lt with h | h
  · rw [at_endpoint hn h]
    constructor
    · exact fun ha => Or.inr ⟨h,ha⟩
    · rintro (⟨k, hk⟩ | ⟨_, ha⟩)
      · omega
      exact ha
  · rw [spectrum_iff hn h, or_iff_left (by omega : ¬(4*m = 7*(n-1) ∧ n % 8 = 5))]

end Directions
