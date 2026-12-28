module

public import Directions.Margin.Sift27Links

/-!
# A uniform bound for the excluded ordered pairs in a row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}

def misses (P W : Finset ℂ) (Y : ℂ → Finset ℂ) (x : ℂ) :=
  (P \ Y x) ∪ ((P.erase x).filter fun y => fan x y ∈ W)

def rejects (P A W : Finset ℂ) (Y : ℂ → Finset ℂ) :=
  A.biUnion fun x => {x} ×ˢ misses P W Y x

theorem misses_card (hg : General P) (hx : x ∈ P) (W : Finset ℂ)
    (Y : ℂ → Finset ℂ) :
    (misses P W Y x).card ≤ (P \ Y x).card + W.card := by
  let U := (P.erase x).filter fun y => fan x y ∈ W
  have hu : U ⊆ P.erase x := filter_subset _ _
  have hsub := hu.trans (erase_subset x P)
  have hn : x ∉ U := fun h => notMem_erase x P (hu h)
  have hw : U.image (fan x) ⊆ W := by
    intro d hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp hy).2
  have hle := card_le_card hw
  rw [card_image_of_injOn (hg.fan_injective hx hsub hn)] at hle
  exact (card_union_le _ U).trans (Nat.add_le_add_left hle _)

theorem row_rejects (hg : General P) (h : Packing (codes P) T a q t)
    (hrow : Rows P A a q R s r Y) (ha : 2 ≤ a) (hq : 0 < q) (hu : q ≤ 1)
    (hm : (lines P).card ≤ 2 * P.card) (hx : x ∈ A) :
    ((misses P (waste (codes P) T q t) Y x).card:ℝ) ≤
      4 * (a:ℝ)⁻¹ * P.card := by
  have hk := (hrow.row x hx).count
  have hp : 0 < a := by omega
  have he : (0:ℝ) < a := by positivity
  have hl : ((P \ Y x).card:ℝ) ≤ 2 * P.card / a := by
    rw [le_div_iff₀ he]
    exact_mod_cast hk
  rw [div_eq_mul_inv] at hl
  have hm' : ((codes P).card:ℝ) ≤ 2 * P.card := by
    rw [← card_lines]
    exact_mod_cast hm
  exact le_trans (Nat.cast_le.mpr (misses_card hg (hrow.sub hx) _ _)) (by
    rw [Nat.cast_add]
    linarith [h.waste hq hu,mul_le_mul_of_nonneg_left hm' (inverse_bounds ha).1.le])

theorem rejects_card (hg : General P) (h : Packing (codes P) T a q t)
    (hrow : Rows P A a q R s r Y) (ha : 2 ≤ a) (hq : 0 < q) (hu : q ≤ 1)
    (hm : (lines P).card ≤ 2 * P.card) :
    ((rejects P A (waste (codes P) T q t) Y).card:ℝ) ≤
      4 * (a:ℝ)⁻¹ * (P.card:ℝ)^2 := by
  unfold rejects
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  have hs := sum_le_sum (s:=A) (fun x hx => row_rejects hg h hrow ha hq hu hm hx)
  simp only [card_product,card_singleton,one_mul]
  rw [sum_const,nsmul_eq_mul] at hs
  refine hs.trans ?_
  have hl : (A.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hrow.sub)
  linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 4 * (a:ℝ)⁻¹ * P.card)]

end Directions.BandGap.Sift
