module

public import Directions.Occupancy.PairGrid
public import Directions.Occupancy.Fan

/-!
# Two samples determine at most two input and output rotations

For a fixed off-circle point p not at the centre, write x = ut and
y = v · code(t-p). The two sample equations eliminate v. The result is a
nonzero polynomial in u of degree at most two.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Grid

variable {p x y X Y u v w : ℂ}

theorem nonzero_norm_defect (hp : ‖p‖ ≠ 1) : 1 - p * conj p ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  rw [Complex.mul_conj'] at he
  have h1 : 1 = ‖p‖ ^ 2 := by exact_mod_cast he
  exact hp (by nlinarith [norm_nonneg p])

theorem rotated_relation (hv : v ≠ 0) (ha : (circleRatio u v p).At x y) :
    y * (u - conj p * x) * u = v * x * (x - u * p) := by
  have he := ha.eq
  change y * (u ^ 2 / v - u * conj p / v * x) = x * (x - u * p) at he
  field_simp at he
  linear_combination he

theorem output_unique (hv : v ≠ 0) (hw : w ≠ 0) (hy : y ≠ 0)
    (ha : (circleRatio u v p).At x y) (hb : (circleRatio u w p).At x y) : v = w := by
  have hn : x * (x - u * p) ≠ 0 := ha.eq ▸ mul_ne_zero hy ha.den
  apply mul_right_cancel₀ hn
  rw [← mul_assoc, ← rotated_relation hv ha, ← mul_assoc w, ← rotated_relation hw hb]

def coefA (p x y X Y : ℂ) := p * (Y * x - y * X)
def coefB (p x y X Y : ℂ) := y * X * (X + p * conj p * x) - Y * x * (x + p * conj p * X)
def coefC (p x y X Y : ℂ) := conj p * x * X * (Y * x - y * X)

theorem pair_polynomial (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : (circleRatio u v p).At x y) (hb : (circleRatio u v p).At X Y) :
    coefA p x y X Y * u ^ 2 + coefB p x y X Y * u + coefC p x y X Y = 0 := by
  apply mul_left_cancel₀ hu
  rw [mul_zero]
  unfold coefA coefB coefC
  linear_combination X * (X - u * p) * rotated_relation hv ha -
    x * (x - u * p) * rotated_relation hv hb

theorem pair_nonzero (h0 : p ≠ 0) (hp : ‖p‖ ≠ 1)
    (hy : y ≠ 0) (hX : X ≠ 0) (hn : x ≠ X) :
    ¬(coefA p x y X Y = 0 ∧ coefB p x y X Y = 0) := by
  rintro ⟨ha, hb⟩
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h0)
  have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero hy hX) (sub_ne_zero.mpr hn.symm))
    (nonzero_norm_defect hp)
  apply hne
  unfold coefB at hb
  rw [he] at hb
  linear_combination hb

def rotated (p : ℂ) (i : ℂ × ℂ) : Pt → Prop :=
  Ratio.chartRel wrap (circleRatio i.1 i.2 p)

theorem two_per_pair {A : Finset ℂ} (h0 : p ≠ 0) (hp : ‖p‖ ≠ 1)
    (hu : ∀ t ∈ A, ‖t‖ = 1) : TwoPerPair (rotated p) (A ×ˢ A) := by
  intro a b hab J hs hboth
  have hn (i : ℂ × ℂ) (hi : i ∈ J) : i.1 ≠ 0 ∧ i.2 ≠ 0 :=
    ⟨unit_ne (hu _ (mem_product.mp (hs hi)).1), unit_ne (hu _ (mem_product.mp (hs hi)).2)⟩
  have hy := unit_ne (wrap_norm a.2)
  have hi : Set.InjOn Prod.fst (J : Set (ℂ × ℂ)) := by
    rintro ⟨u, v⟩ huv ⟨w, z⟩ hwz he
    change u = w at he
    subst w
    exact Prod.ext rfl (output_unique (hn _ huv).2 (hn _ hwz).2 hy
      (hboth _ huv).1 (hboth _ hwz).1)
  rw [← card_image_of_injOn hi]
  by_contra! hc
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := two_lt_card.mp hc
  have he (u : ℂ) (ht : u ∈ J.image Prod.fst) :
      coefA p (wrap a.1) (wrap a.2) (wrap b.1) (wrap b.2) * u ^ 2 +
      coefB p (wrap a.1) (wrap a.2) (wrap b.1) (wrap b.2) * u +
      coefC p (wrap a.1) (wrap a.2) (wrap b.1) (wrap b.2) = 0 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact pair_polynomial (hn i hi).1 (hn i hi).2 (hboth i hi).1 (hboth i hi).2
  obtain ⟨hA, hB, _⟩ := quadratic_vanish huv huw hvw (he u hu) (he v hv) (he w hw)
  have hx : wrap a.1 ≠ wrap b.1 := by
    intro hf
    obtain ⟨i, hi, _⟩ := mem_image.mp hu
    obtain ⟨ha, hb⟩ := hboth i hi
    unfold rotated Ratio.chartRel at ha hb
    rw [hf] at ha
    exact hab (Prod.ext (wrap_injective hf) (wrap_injective (ha.unique hb)))
  exact pair_nonzero h0 hp hy (unit_ne (wrap_norm b.1)) hx ⟨hA, hB⟩

end Grid
end Directions
