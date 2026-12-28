module

public import Directions.NearMinimum.WireCover

/-!
# A second-moment bound beyond the square-root range
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {F : Finset (Finset ℂ)}

def totalHits (F : Finset (Finset ℂ)) := ∑ X∈F, X.card

theorem intersections (hg : General P) (hh : ∀ X∈F, Full P X) :
    totalHits F ^ 2 ≤ P.card*(4*F.card^2 + totalHits F) := by
  have h := weighted F P id (fun _ => 1) (fun X hx => (hh _ hx).sub)
  simp only [id_eq,sum_const,smul_eq_mul,mul_one,one_pow] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  have hs (X) (hx : X∈F) : (∑ Y∈F, (X∩Y).card)≤4*F.card+X.card := by
    have hr (Y) (hy : Y∈F) : (X∩Y).card≤4+(if X=Y then X.card else 0) := by
      split
      next he => rw [he,inter_self];omega
      next he => by_contra! ht;exact he ((hh X hx).same hg (hh Y hy) (by omega))
    apply (sum_le_sum hr).trans_eq
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm]
    simp [hx]
  apply (sum_le_sum hs).trans_eq
  rw [sum_add_distrib,sum_const,smul_eq_mul,totalHits]
  ring

def modest (P : Finset ℂ) := ∀ X, Full P X → 3*X.card≤2*P.card

theorem large_incidence (hg : General P) (ht : 36*P.card≤r^2) :
    8*totalHits (family P r) ≤ 9*P.card := by
  let F := family P r
  have hh (X) (hx : X∈F) := in_family.mp hx
  have he := intersections hg (F:=F) (fun X hx => (hh X hx).1)
  have ht' : r*F.card≤totalHits F := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun _ hx => (hh _ hx).2
  have hp := Nat.pow_le_pow_left ht' 2
  rw [mul_pow] at hp
  have hf := (Nat.mul_le_mul_right (F.card^2) ht).trans hp
  change 8*totalHits F ≤ 9*P.card
  by_cases hz : totalHits F=0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  linarith only [hf,he]

theorem large_squares (hg : General P) (ht : 36*P.card≤r^2) (hm : modest P) :
    4*(∑ X∈family P r, X.card^2)≤3*P.card^2 := by
  have hh (X) (hx : X∈family P r) : 3*X.card^2≤2*P.card*X.card := by
    rw [sq,←mul_assoc]
    exact Nat.mul_le_mul_right _ (hm X (in_family.mp hx).1)
  have hs := sum_le_sum hh
  rw [←mul_sum,←mul_sum,←totalHits] at hs
  have ht' := Nat.mul_le_mul_left P.card (large_incidence hg ht)
  linarith only [ht',hs]

end Wiring

end Directions
