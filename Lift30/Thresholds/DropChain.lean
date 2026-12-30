/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropTrack
public import Lift30.Thresholds.DropMinimum
public import Lift30.Background.Orders.Corona28Class

/-!
# All prefixes in the original coordinate system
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


open Turn.Petals

def chain (T : PlaneMap) (g : ℂ) (t p : ℕ) : Finset ℂ := (layers g t p).image T

variable {T : PlaneMap}

theorem chain_mono (T : PlaneMap) (g : ℂ) (t : ℕ) : Monotone (chain T g t) := by
  intro i j h
  apply image_subset_image
  intro x hx
  obtain ⟨k,hk,hx⟩ := mem_layers.mp hx
  exact mem_layers.mpr ⟨k,hk.trans_le h,hx⟩

theorem chain_card (T : PlaneMap) (p : ℕ) (ht : 0 < t) (hu : ‖g‖ = 1)
    (ha : Aperiodic g) : (chain T g t p).card = p*t := by
  rw [chain,card_image_of_injective _ T.injective,
    layers_size ht (unit_ne hu) (ha.distinct ht p) le_rfl]

theorem chain_count (T : PlaneMap) (hp : 0 < p) (ht : 5 ≤ t) (hu : ‖g‖ = 1)
    (ha : Aperiodic g) : (lines (chain T g t p)).card = (2*p-1)*t := by
  have ht' : 0 < t := by omega
  have he (n : ℕ) : (layers g t n).card = n*t :=
    layers_size ht' (unit_ne hu) (ha.distinct ht' n) le_rfl
  have hc := layers_unit (k := p) ht' hu
  have hh := codes_le_square hc
  rw [layers_mul ht' hp,he] at hh
  have hgap : (codes (layers g t p)).card+5 ≤ 2*(layers g t p).card := by
    rw [he,← mul_assoc]
    rw [Nat.sub_mul,one_mul] at hh
    have hl := Nat.mul_le_mul_right t (show 1 ≤ 2*p by omega)
    omega
  rw [chain,card_lines_affine,card_lines,codes_eq_square hc hgap,layers_mul ht' hp,he]

theorem Full.chain (h : Full P K q t F) (hp : Over K P) (hq : 2 ≤ q) :
    ∃ (T : PlaneMap) (g : ℂ), ‖g‖ = 1 ∧ Aperiodic g ∧
      (∀ w : ℂ, IsPrimitiveRoot w t → g ∈ cyclo w) ∧ P = Drop.chain T g t q := by
  obtain ⟨a,g,_,hf,he,hg⟩ := h.stack hp hq
  let H := multiplyBy a (unit_ne hf.anchor)
  refine ⟨H.trans F.symm,g,hf.step,hf.infinite,hg,?_⟩
  have hs : P.image F = (layers g t q).image H := he
  rw [← image_affine_symm F P,hs,image_image]
  rfl

end Directions.BandGap.Lift.Drop
