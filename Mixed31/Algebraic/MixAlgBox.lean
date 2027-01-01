/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedSharpUpper
public import Profile31.Upper.CGTwoStrings
public import Profile31.Upper.CGTwoMahler

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Minkowski sums of translated digit columns, with no freeness condition. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

variable {ι : Type*} {E : Finset ι} {j : ι}

theorem sum_bound (E : Finset ι) (F : ι → Finset ℂ) :
    (∑ i∈E,F i).card ≤ ∏ i∈E,(F i).card := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert i E hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact card_add_le.trans (Nat.mul_le_mul_left _ ih)

theorem sum_zero_mem (E : Finset ι) (F : ι → Finset ℂ) (hf : ∀ i,0∈F i) :
    0∈∑ i∈E,F i := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert i E hi ih =>
    rw [sum_insert hi]
    simpa only [zero_add] using add_mem_add (hf i) ih

theorem sum_strings (F : ι → Finset ℂ) (hj : j∈E) (hs : Two.Strings h (F j) x) :
    Two.Strings h (∑ i∈E,F i) x := by
  rw [←sum_erase_add E F hj]
  intro y hy
  obtain ⟨z,hz,w,hw,rfl⟩ := mem_add.mp hy
  obtain ⟨t,ht,hh⟩ := hs _ hw
  exact ⟨t,ht,fun b hb => by rw [add_assoc];exact add_mem_add hz (hh b hb)⟩

theorem atomic (E : Finset ι) (u : ℂ) (v : Fin r → ℂ)
    (a : ι → ℂ) (l : ι → ℕ) (hh : 2≤h) :
    ∃ Y : Finset ℂ,0∈Y ∧ log Y.card ≤ ∑ i∈E,(r:ℝ)*log (digits h u (l i)).card ∧
      ∀ i∈E,∀ z<l i,∀ b,Step Y (Y.card/h) (u^z*(a i*v b)) := by
  let F := fun i => Two.sums (fun b => a i*v b) (digits h u (l i))
  let Y := ∑ i∈E,F i
  have h₀ : 0∈Y := sum_zero_mem _ _ (fun _ => Two.sums_zero _ (digit_zero hh _ _))
  refine ⟨Y,h₀,?_,?_⟩
  · have hY : 0<(Y.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,h₀⟩)
    have hc' : (Y.card:ℝ)≤∏ i∈E,((digits h u (l i)).card:ℝ)^r := by
      exact_mod_cast (sum_bound E F).trans (prod_le_prod (fun _ _ => Two.sums_card _ _))
    apply (log_le_log hY hc').trans
    rw [log_prod (fun i _ => pow_ne_zero r (Nat.cast_ne_zero.mpr
      (card_pos.mpr ⟨_,digit_zero hh u (l i)⟩).ne'))]
    simp only [log_pow,le_refl]
  intro i hi z hz b
  have hs : Two.Strings h (F i) (u^z*(a i*v b)) :=
    Two.sums_strings (fun j => a i*v j) b (fun _ hx => Tower.fibre hx hz)
  have hY := sum_strings F hi hs
  refine ⟨fun _ _ he => add_right_cancel he,?_⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0<h)).mpr
  rw [Nat.mul_comm]
  exact hY.boundary

theorem columns {D : ℕ} {Q : Fin D → ℂˣ} (v : Fin r → ℂ) (a : ι → ℂ)
    (l : ι → ℕ) (hh : 2≤h)
    (hc : ∀ t∈levels Q n, ∃ i∈E, ∃ z<l i,t⁻¹=u^z*a i) :
    ∃ Y : Finset ℂ,0∈Y ∧ log Y.card ≤ ∑ i∈E,(r:ℝ)*log (digits h u (l i)).card ∧
      Moves Y (Y.card/h) (Wulff.directions Q v n) := by
  obtain ⟨Y,h₀,hc',hm⟩ := atomic E u v a l hh
  refine ⟨Y,h₀,hc',?_⟩
  intro y hy
  obtain ⟨⟨b,t⟩,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,z,hz,he⟩ := hc t (mem_product.mp ht).2
  change Step Y _ (v b/t)
  rw [div_eq_mul_inv,he,show v b*(u^z*a i)=u^z*(a i*v b) by ring]
  exact hm i hi z hz b

end MixedMahler

end ComplexGap

end Directions.Critical
