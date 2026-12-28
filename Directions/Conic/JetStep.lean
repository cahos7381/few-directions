module

public import Directions.Conic.JetQuotient

/-!
# Dividing out an anchor in a compatible family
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

variable {W S : ℂ → ℝ[X]}

theorem distinct_at (hp : Regular P) (hx : x∈P)
    (hy : y∈P.erase x) (hz : z∈P.erase x) (hne : y≠z) :
    (track y).eval (slope y z)≠(track x).eval (slope y z) := by
  intro h
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  have h' := (collision (hp.re_ne hy hx hyx)).mp h
  exact hzx (slope_injective hp hy (mem_erase.mpr ⟨hne.symm,hz⟩)
    (mem_erase.mpr ⟨hyx.symm,hx⟩) h'.symm)

theorem step (hp : Regular P) (hx : x∈P) (hw : coherent P W)
    (hd : ∀ y∈P,(W y).natDegree≤k+1) :
    ∃ S : ℂ → ℝ[X], coherent (P.erase x) S ∧
      (∀ y∈P.erase x,(S y).natDegree≤k) ∧
      ∀ y∈P.erase x,W y-W x=(track y-track x)*S y := by
  have hh (y : ℂ) (hy : y∈P.erase x) : ∃ H : ℝ[X], H.natDegree≤k ∧
      W y-W x=(track y-track x)*H := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact difference (hp.re_ne hy hx hne) (hd _ hy) (hd _ hx) (hw y hy x hx hne)
  choose! S hS h using hh
  refine ⟨S,?_,hS,h⟩
  intro y hy z hz he
  have hy' := (mem_erase.mp hy).2
  have hz' := (mem_erase.mp hz).2
  have hr := (collision (hp.re_ne hy' hz' he) (t:=slope y z)).mpr rfl
  have ha := congrArg (Polynomial.eval (slope y z)) (h y hy)
  have hb := congrArg (Polynomial.eval (slope y z)) (h z hz)
  simp only [eval_sub,eval_mul] at ha hb
  rw [hw _ hy' _ hz' he,hb,←hr] at ha
  exact mul_left_cancel₀ (sub_ne_zero.mpr (distinct_at hp hx hy hz he)) ha.symm

theorem constant (hx : x∈P) (hy : y∈P) (hw : coherent P W)
    (hd : ∀ z∈P,(W z).natDegree≤0) : W x=W y := by
  by_cases h : x=y
  · rw [h]
  have he := hw _ hx _ hy h
  have hx' := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd x hx))
  have hy' := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd y hy))
  rw [hx',hy',eval_C,eval_C] at he
  rw [hx',hy',he]

end Jet

end Directions
