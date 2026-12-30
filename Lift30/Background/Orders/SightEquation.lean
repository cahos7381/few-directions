module

public import Directions.Margin.JamisonRelations
public import Lift30.Background.Results.JamisonSquareRoot

/-!
# Six monomials encode concurrency of three directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def weight (a b c : ℂ) : Fin 6 → ℂ :=
  ![c-b, a-c, b-a, conj c-conj b, conj a-conj c, conj b-conj a]

def row (a b c x : ℂ) : Fin 6 → ℂ :=
  ![fan a x, fan b x, fan c x, fan b x * fan c x, fan c x * fan a x, fan a x * fan b x]

theorem basic (a x : ℂ) : fan a x * (conj x-conj a) = x-a := by
  by_cases h : x=a
  · simp [h]
  rw [fan,code,←map_sub,div_mul_cancel₀ _ (by simpa only [map_ne_zero] using sub_ne_zero.mpr h)]

theorem equation (a b c x : ℂ) : ∑ j, weight a b c j * row a b c x j = 0 := by
  simp [Fin.sum_univ_succ,weight,row]
  linear_combination (fan b x - fan c x) * basic a x +
    (fan c x - fan a x) * basic b x + (fan a x - fan b x) * basic c x

theorem roots_row (hh : 0<h) (ha : fan a x ∈ roots h) (hb : fan b x ∈ roots h)
    (hc : fan c x ∈ roots h) (i : Fin 6) : row a b c x i ∈ roots h := by
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact mul_mem_roots hh hb hc
  · exact mul_mem_roots hh hc ha
  exact mul_mem_roots hh ha hb

def limit := Mann.capacity 6

theorem cover (hh : 0<h) (hbc : b≠c)
    (ha : ∀ x∈S, fan a x ∈ roots h)
    (hb : ∀ x∈S, fan b x ∈ roots h) (hc : ∀ x∈S, fan c x ∈ roots h) :
    ∃ U : Finset ℂ, U.card ≤ limit ∧ ∀ x∈S, ∃ j : Fin 6, j≠0 ∧ fan a x / row a b c x j ∈ U := by
  have hd : weight a b c 0 ≠ 0 := sub_ne_zero.mpr hbc.symm
  have h' := Mann.cover (S:=S) (F:=row a b c) hh
    (fun x hx => roots_row hh (ha x hx) (hb x hx) (hc x hx))
    (fun x _ => equation a b c x) hd
  rw [Fintype.card_fin] at h'
  exact h'

end Sight

end Directions
