/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropTorsion
public import Lift30.Background.Orders.Corona28Stack

/-!
# Rational-angle classes on a degree-minimizing configuration
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona
open scoped Pointwise
variable {t q p : ℕ} {P : Finset ℂ} {x y a g w : ℂ}
  {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K] {F : PlaneMap}


namespace Full

variable (h : Full P K q t F) (hp : Over K P)
include h hp

theorem phase_iff (hx : x ∈ P.image F) (hy : y ∈ P.image F) :
    Corona.phase x = Corona.phase y ↔ x^t = y^t := by
  rw [Corona.phase_eq (h.unit _ hx) (h.unit _ hy)]
  have ht := h.large
  constructor
  · rintro ⟨m,hm,he⟩
    have hz := unit_ne (h.unit _ hy)
    have ht' := h.torsion hp hx hy hm (by rw [div_pow,he,div_self (pow_ne_zero _ hz)])
    rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hz)] at ht'
  exact fun he => ⟨t,by omega,he⟩

theorem orbit (s : ℝ) : InOrbit (cell (P.image F) s) t := by
  intro x hx y hy
  obtain ⟨hx,he⟩ := mem_cell.mp hx
  obtain ⟨hy,hf⟩ := mem_cell.mp hy
  exact (h.phase_iff hp hx hy).mp (he.trans hf.symm)

theorem cell_size {s : ℝ} (hs : s ∈ (P.image F).image Corona.phase) :
    (cell (P.image F) s).card = t := by
  have ht : 0 < t := by have := h.large;omega
  apply le_antisymm ((h.orbit hp s).card ht fun x hx => h.unit x (mem_cell.mp hx).1)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  refine le_trans (layer_size ht (unit_ne (h.unit _ hx))).ge (card_le_card ?_)
  intro y hy
  have hh := layer_sub h.periodic hx hy
  refine mem_cell.mpr ⟨hh,(h.phase_iff hp hh hx).mpr ?_⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  rw [mul_pow,(mem_roots ht).mp hu,one_mul]

theorem width : Corona.classes (P.image F) = q := by
  have he := sum_card_fiberwise_eq_card_filter (P.image F) ((P.image F).image Corona.phase) Corona.phase
  rw [filter_true_of_mem (fun _ hz => mem_image_of_mem Corona.phase hz),
    card_image_of_injective _ F.injective,h.size] at he
  have hh := h.large
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0<t)
  rw [← he,Corona.classes,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hs => (h.cell_size hp hs).symm

omit hp [FiniteDimensional ℚ K] in
theorem small (hq : 2 ≤ q) : (P.image F * P.image F).card < 2*(P.image F).card := by
  have ht := h.large
  have hn : (lines (P.image F)).card + t = 2*(P.image F).card := by
    rw [card_lines_affine,h.directions,card_image_of_injective _ F.injective,h.size]
    rw [Nat.sub_mul,one_mul,Nat.mul_assoc]
    exact Nat.sub_add_cancel (by have := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left t (by omega : 0 < q));omega)
  have he := (unit_frame h.unit (by omega)).1
  rw [card_lines,he,card_image_of_injective _ neg_injective] at hn
  omega

end Full

end Directions.BandGap.Lift.Drop
