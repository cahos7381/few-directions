/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedSharpBox

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Padded simplex words and the exact total number of base-b digits. -/

namespace ComplexGap

namespace MixedSharp

open Wulff
open scoped Topology

variable {d r n b k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x : ℂ}

open TaperD

local instance (priority := high) : DecidableEq Wulff.Group := fun _ _ => Classical.propDecidable _

theorem digit_count (d n : ℕ) :
    ∑ a∈words d n,a 0=(n+d).choose (d+1) := by
  induction n with
  | zero => simp [Khovanskii.zero_words]
  | succ n ih =>
    rw [Khovanskii.word_unit_sum,sum_add_distrib,ih,sum_const,smul_eq_mul,mul_one,
      Khovanskii.card_words,Nat.succ_add,Nat.choose_succ_succ,add_comm]

theorem width_count (d r b h n : ℕ) :
    ∏ p∈(univ : Finset (Fin r)) ×ˢ words d n,h*b^(p.2 0)=
      h^(r*(n+d).choose d)*b^(r*(n+d).choose (d+1)) := by
  rw [prod_product]
  simp only [prod_mul_distrib,prod_const,Khovanskii.card_words,prod_pow_eq_pow_sum,digit_count,
    card_univ,Fintype.card_fin,←pow_mul]
  rw [mul_comm r,mul_comm r]

theorem bounded_word (hx : x∈levels q n) :
    ∃ a : Word d,∑ i,a i≤n ∧ x=power q a := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  refine ⟨fun i => a i.succ,?_,?_⟩
  · have h := mem_words.mp ha
    rw [Fin.sum_univ_succ] at h
    rw [←h]
    exact Nat.le_add_left _ _
  rw [scalar,TaperD.value,Fin.sum_univ_succ]
  simp only [generators,Fin.cons_zero,smul_zero,zero_add,
    Fin.cons_succ,toMul_sum,toMul_nsmul,toMul_ofMul,Units.coe_prod,Units.val_pow_eq_pow_val,power]

theorem padded (hb : 1≤b) (hq : (q 0:ℂ)=b) (hx : x∈levels q n) (v : ℂ) :
    ∃ a∈words d n, ∃ j : ℕ, j≤b^(a 0) ∧ v/x=j*(v/power q a) := by
  obtain ⟨a,ha,he⟩ := bounded_word hx
  let t := n-∑ i,a i
  let a' : Word d := a+Pi.single 0 t
  have h : a'∈words d n := by
    apply mem_words.mpr
    simp [a',Pi.single_apply,sum_add_distrib,t,Nat.add_sub_of_le ha]
  have hs : power q a'=x*(b:ℂ)^t := by
    rw [←hq,he]
    simp only [power,a',Pi.add_apply,pow_add,prod_mul_distrib]
    simp [Pi.single_apply,apply_ite]
  have hb' : (b:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨a',h,b^t,Nat.pow_le_pow_right hb ?_,?_⟩
  · simp [a']
  rw [hs,Nat.cast_pow,div_mul_eq_div_div,mul_div_cancel₀ _ (pow_ne_zero _ hb')]

end MixedSharp

end ComplexGap

end Directions.Critical
