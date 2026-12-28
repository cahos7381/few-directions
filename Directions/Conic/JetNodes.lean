module

public import Directions.NearMinimum.WireEdge

/-!
# Crossings of dual lines and a vanishing criterion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def track (x : ℂ) : ℝ[X] := C x.re*X-C x.im

theorem track_deg (x : ℂ) : (track x).natDegree ≤ 1 :=
  (natDegree_sub_le ..).trans (max_le (by
    exact (natDegree_mul_le ..).trans (by simp)) (by simp))

theorem projection (x : ℂ) (t : ℝ) : (track x).eval t=x.re*t-x.im := by
  simp [track]

theorem gap_eq (hx : x.re≠y.re) :
    (x.re-y.re)*slope x y=x.im-y.im := by
  rcases lt_or_gt_of_ne hx with h|h
  · rw [slope_eq h]
    have he := div_mul_cancel₀ (y.im-x.im) (sub_ne_zero.mpr h.ne')
    nlinarith
  rw [slope_symm,slope_eq h]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')

theorem collision (hx : x.re≠y.re) :
    (track x).eval t=(track y).eval t ↔ slope x y=t := by
  rw [projection,projection]
  have hh := gap_eq hx
  constructor
  · intro he
    exact mul_left_cancel₀ (sub_ne_zero.mpr hx) (by linarith)
  intro he
  rw [he] at hh
  linarith

theorem track_sub (hx : x.re≠y.re) :
    track x-track y=C (x.re-y.re)*(X-C (slope x y)) := by
  unfold track
  rw [mul_sub,←C_mul,gap_eq hx,map_sub,map_sub]
  ring

def packet (S : Finset ℝ) : ℝ[X] := ∏ d∈S, (X-C d)

theorem node (t : ℝ) : (packet D).eval t=0 ↔ t∈D := by
  simp [packet,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem packet_degree (D : Finset ℝ) : (packet D).natDegree = D.card := by
  simp [packet,natDegree_prod_of_monic,monic_X_sub_C]

theorem zero_test (h : F.natDegree<D.card) (he : ∀ t∈D,F.eval t=0) : F=0 := by
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero F
    (f:=fun x : D => (x:ℝ)) Subtype.val_injective (fun x => he _ x.property) (by simpa using h)

theorem packet_ne (D : Finset ℝ) : packet D≠0 :=
  prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

theorem packet_root (ht : t∈D) : packet D=(X-C t)*packet (D.erase t) :=
  (mul_prod_erase D (fun t => X-C t) ht).symm

end Jet

end Directions
