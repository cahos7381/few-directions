module

public import Lift30.Background.Groups.BoundedCoverMoment

/-!
# The number of ordered chords whose labels have odd exponent
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates Turn Turn.Shapes
variable {A B H U : Finset ℂˣ} {x y z p : ℂˣ} {P : Finset ℂ}
  {k a b n m N u v w h t l i j : ℕ}
def lowerHalf (A : Finset ℂˣ) (h : ℕ) := A.filter (fun x => x^h=1)
def upperHalf (A : Finset ℂˣ) (h : ℕ) := A.filter (fun x => x^h≠1)
def dark (h : ℕ) := cyc (2*h) \ cyc h

theorem halves (A : Finset ℂˣ) (h : ℕ) :
    (lowerHalf A h).card+(upperHalf A h).card=A.card :=
  A.card_filter_add_card_filter_not (fun x => x^h=1)

theorem dark_card (hh : 0<h) : (dark h).card=h := by
  have hp : 0<2*h := by omega
  rw [dark,card_sdiff_of_subset (cyc_sub hh hp (dvd_mul_left ..)),cyc_card hp,cyc_card hh]
  omega

theorem signs (hh : 0<h) (hx : x∈cyc (2*h)) : x^h=1 ∨ x^h= -1 := by
  have hv : (x^h)^2=1 := by rw [←pow_mul,mul_comm h];exact (cyc_mem (by omega)).mp hx
  have he : ((x^h:ℂˣ) : ℂ)^2=1 := by rw [←Units.val_pow_eq_pow_val,hv,Units.val_one]
  rcases sq_eq_one_iff.mp he with he|he
  · exact .inl (Units.ext he)
  exact .inr (Units.ext he)

theorem dark_step (hh : 0<h) (hx : x∈cyc (2*h)) (hy : y∈cyc (2*h)) :
    x*y∈dark h ↔ if x^h=1 then y^h≠1 else y^h=1 := by
  have ht : x*y∈cyc (2*h) := (cyc_group (by omega)).mul_mem hx hy
  rw [dark,mem_sdiff,and_iff_right ht,cyc_mem hh,mul_pow]
  have hn : (-1:ℂˣ)≠1 := by
    intro he
    have : (-1:ℂ)=1 := congrArg Units.val he
    norm_num at this
  rcases signs hh hx with hs|hs <;> rcases signs hh hy with hs'|hs' <;> simp [hs,hs',hn]

theorem dark_diag (hh : 0<h) (ha : A⊆cyc (2*h)) (hz : z∈dark h) :
    diag A z=0 := by
  rw [diag,card_eq_zero]
  refine eq_empty_of_forall_notMem fun x hv => ?_
  obtain ⟨hx,rfl⟩ := mem_filter.mp hv
  rw [dark_step hh (ha hx) (ha hx)] at hz
  split at hz <;> contradiction

theorem color_count (hh : 0<h) (ha : A⊆cyc (2*h)) :
    (∑ z∈dark h, s A z) = 2*(lowerHalf A h).card*(upperHalf A h).card := by
  let X := lowerHalf A h
  let Y := upperHalf A h
  let T := fun x => (translate x A)∩dark h
  have he (x : ℂˣ) (hx : x∈A) : (T x).card=if x^h=1 then Y.card else X.card := by
    have ht : T x=translate x (A.filter fun y => x*y∈dark h) := by
      ext z
      rw [show T x=translate x A∩dark h by rfl,mem_inter,mem_translate_inv,mem_translate_inv,
        mem_filter,mul_inv_cancel_left]
    rw [ht,card_translate]
    split
    · rename_i hv
      exact congrArg Finset.card (filter_congr (fun _ hy => by
        rw [dark_step hh (ha hx) (ha hy),ite_eq_left hv]))
    rename_i hv
    exact congrArg Finset.card (filter_congr (fun _ hy => by
      rw [dark_step hh (ha hx) (ha hy),ite_eq_right hv]))
  have ht := count_both A (dark h) T (fun _ _ => inter_subset_right)
  have hb (z) (hz : z∈dark h) : (A.filter fun x => z∈T x).card=s A z := by
    simp only [T,mem_inter,hz,and_true,s]
  rw [sum_congr rfl hb,sum_congr rfl he,sum_ite] at ht
  rw [←ht,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  change X.card*Y.card+Y.card*X.card=2*X.card*Y.card
  ring

end Pressure.Cover

end Directions
