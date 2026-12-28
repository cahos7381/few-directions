module

public import Directions.Reduction.JamisonLogLimit
public import Directions.Reduction.JamisonHankel

/-!
# Extremal finite subsets and the cost of exchanging one point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}

/-- Squared modulus of a weighted Vandermonde determinant. -/
def score (v : ℂ) (w : ℂ → ℂ) (S : Finset ℂ) :=
  ∏ x ∈ S, (‖w x‖ * ‖jac S v x‖)

/-- Squared modulus of a one-column exchange coordinate. -/
def ratio (v : ℂ) (w : ℂ → ℂ) (S : Finset ℂ) (x y : ℂ) :=
  ‖w y‖ / ‖w x‖ * ((∏ z ∈ S.erase x, gap v y z) / ‖jac S v x‖)^2

structure Chosen (v : ℂ) (w : ℂ → ℂ) (A S : Finset ℂ) : Prop where
  nonreal : v.im ≠ 0
  nonzero : ∀ z∈A, w z ≠ 0
  sub : S⊆A
  optimal : ∀ B⊆A, B.card=S.card → score v w B ≤ score v w S

theorem choose_maximum (hv : v.im≠0) (hw : ∀ x∈A, w x≠0) (hl : l≤A.card) :
    ∃ S, S.card=l ∧ Chosen v w A S := by
  obtain ⟨S,hS,h⟩ := exists_max_image (powersetCard l A) (score v w)
    (powersetCard_nonempty.mpr hl)
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hS
  exact ⟨S,he,hv,hw,hs,fun _ ha hb => h _ (mem_powersetCard.mpr ⟨ha,hb.trans he⟩)⟩

theorem score_pos (hv : v.im≠0) (hw : ∀ x∈S, w x≠0) : 0<score v w S :=
  prod_pos fun x hx => mul_pos (norm_pos_iff.mpr (hw x hx))
    (norm_pos_iff.mpr (jac_ne hv S x))

theorem jac_mod (v z : ℂ) (S : Finset ℂ) :
    ‖jac S v z‖ = ∏ x∈S.erase z, gap v z x := by
  rw [jac,gapsAt,norm_prod];rfl

theorem score_insert (v : ℂ) (w : ℂ → ℂ) (hx : x∉S) :
    score v w (insert x S) = score v w S * ‖w x‖ * (∏ z∈S, gap v x z)^2 := by
  have he (z) (hz : z∈S) : ‖w z‖ * ‖jac (insert x S) v z‖ =
      (‖w z‖ * ‖jac S v z‖)*gap v x z := by
    have hn : x≠z := by rintro rfl;exact hx hz
    rw [jac_mod,jac_mod,erase_insert_of_ne hn,prod_insert (fun h => hx (mem_erase.mp h).2),
      gap_symm v z x]
    ring
  unfold score
  rw [prod_insert hx,jac_mod v x,erase_insert hx,prod_congr rfl he,prod_mul_distrib]
  ring

theorem Chosen.exchange (h : Chosen v w A S) (hx : x∈S) (hy : y∈A \ S) :
    ratio v w S x y ≤ 1 := by
  have hx' := notMem_erase x S
  have hy' : y ∉ S.erase x := fun hh => (mem_sdiff.mp hy).2 (mem_erase.mp hh).2
  have hs := h.optimal (insert y (S.erase x))
    (insert_subset (mem_sdiff.mp hy).1 ((erase_subset ..).trans h.sub))
    (by rw [card_insert_of_notMem hy',card_erase_add_one hx])
  have hg := score_insert v w hx'
  rw [insert_erase hx,←jac_mod] at hg
  rw [score_insert v w hy',hg] at hs
  have hp := score_pos h.nonreal (S:=S.erase x) (w:=w)
    (fun _ ht => h.nonzero _ (h.sub (mem_erase.mp ht).2))
  have hw := norm_pos_iff.mpr (h.nonzero _ (h.sub hx))
  have hj := norm_pos_iff.mpr (jac_ne h.nonreal S x)
  rw [ratio,div_pow,div_mul_div_comm,div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_assoc] using hs)

end Fekete

end Directions
