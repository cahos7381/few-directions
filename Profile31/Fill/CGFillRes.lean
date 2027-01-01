/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Fill

/-! The first nonzero coefficient of a shifted resultant. The polynomial
annihilating the multiplier may have repeated roots or common factors
with the digit difference. -/

open Polynomial

def skip (z : ℂ) := if z=0 then (1:ℂ) else z

theorem skip_ne (z : ℂ) : skip z ≠ 0 := by
  unfold skip
  split <;> simp_all

theorem initial (S : Multiset ℂ) :
    ∃ (k : ℕ) (p : ℂ[X]), (S.map fun z => C z+X).prod = X^k*p ∧
      p.eval 0=(S.map skip).prod := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0,1,by simp⟩
  | cons z S ih =>
    obtain ⟨k,p,hp,he⟩ := ih
    simp only [Multiset.map_cons,Multiset.prod_cons,hp]
    by_cases hz : z=0
    · subst z
      exact ⟨k+1,p,by rw [map_zero,zero_add,pow_succ',mul_assoc],by simp [skip,he]⟩
    exact ⟨k,(C z+X)*p,by ring,by simp [skip,hz,he]⟩

def complexify (P : ℤ[X]) : ℂ[X] := P.map (Int.castRingHom ℂ)

def shift (P : ℤ[X]) : ℤ[X][X] := P.map C + C X

theorem base_map (P : ℤ[X]) :
    (P.map (C : ℤ →+* ℤ[X])).map (mapRingHom (Int.castRingHom ℂ)) =
      (complexify P).map C := by
  have he : (mapRingHom (Int.castRingHom ℂ)).comp C =
      (C : ℂ →+* ℂ[X]).comp (Int.castRingHom ℂ) := by
    exact RingHom.ext (fun _ => map_C _)
  rw [Polynomial.map_map,he,complexify,Polynomial.map_map]

theorem shift_map (P : ℤ[X]) :
    (shift P).map (mapRingHom (Int.castRingHom ℂ)) = (complexify P).map C+C X := by
  rw [shift,Polynomial.map_add,base_map,map_C]
  exact congrArg (fun x => (complexify P).map C+C x) (map_X (Int.castRingHom ℂ))

theorem res_map (P D : ℤ[X]) (n : ℕ) (hD : D.natDegree ≤ n) :
    complexify (resultant (P.map C) (shift D) P.natDegree n) =
      C ((complexify P).leadingCoeff^n) *
        (((complexify P).roots.map (fun z => (complexify D).eval z)).map
          (fun z => C z+X)).prod := by
  let F := complexify P
  have hdeg : ((complexify D).map C+C X).natDegree ≤ n :=
    natDegree_add_le_of_degree_le (natDegree_map_le.trans (natDegree_map_le.trans hD))
      (by simp)
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hd : (F.map C).natDegree=P.natDegree := by
    rw [natDegree_map_eq_of_injective C_injective]
    exact natDegree_map_eq_of_injective hi P
  have he := resultant_eq_prod_eval _ _ n hdeg ((IsAlgClosed.splits F).map C)
  rw [hd,leadingCoeff_map_of_injective C_injective,
    ← roots_map_of_injective_of_card_eq_natDegree C_injective
      (IsAlgClosed.splits F).natDegree_eq_card_roots.symm] at he
  change mapRingHom (Int.castRingHom ℂ) _ = _
  rw [←resultant_map_map,base_map,shift_map,he,map_pow]
  simp only [F,Multiset.map_map,Function.comp_def,eval_add,eval_C,eval_map,eval₂_hom]

theorem complexify_ne {P : ℤ[X]} (hp : P ≠ 0) : complexify P ≠ 0 :=
  (Polynomial.map_ne_zero_iff (f:=Int.castRingHom ℂ) Int.cast_injective).mpr hp

theorem coeff_bound {R : ℤ[X]} {z : ℂ} {k : ℕ} {p : ℂ[X]}
    (hz : z ≠ 0) (hp : p.eval 0 ≠ 0)
    (he : complexify R = C z * (X^k*p)) : 1 ≤ ‖z‖ * ‖p.eval 0‖ := by
  have h := congrArg (fun r : ℂ[X] => r.coeff (0+k)) he
  change (complexify R).coeff (0+k) = (C z*(X^k*p)).coeff (0+k) at h
  rw [complexify,coeff_map,coeff_C_mul,coeff_X_pow_mul,coeff_zero_eq_eval_zero] at h
  change ((R.coeff (0+k):ℤ):ℂ) = z * p.eval 0 at h
  have hn : R.coeff (0+k) ≠ 0 := by
    intro hn
    rw [hn,Int.cast_zero] at h
    exact mul_ne_zero hz hp h.symm
  rw [←norm_mul,←h,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

theorem norm_prod (S : Multiset ℂ) :
    ‖S.prod‖ = (S.map (fun z => ‖z‖)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih => simp [ih]

/-- A product lower bound excluding exactly the vanishing evaluations. -/
theorem res_lower {P D : ℤ[X]} {n : ℕ} (hp : P ≠ 0) (hd : D.natDegree ≤ n) :
    1 ≤ ‖(complexify P).leadingCoeff‖^n *
      ((complexify P).roots.map (fun z => ‖skip ((complexify D).eval z)‖)).prod := by
  let S := (complexify P).roots.map fun z => (complexify D).eval z
  obtain ⟨k,p,hp',he⟩ := initial S
  have hv := res_map P D n hd
  rw [hp'] at hv
  have hz := pow_ne_zero n (leadingCoeff_ne_zero.mpr (complexify_ne hp))
  have hm : p.eval 0 ≠ 0 := by
    rw [he]
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨z,_,h⟩ := Multiset.mem_map.mp h
    exact skip_ne z h
  have hl := coeff_bound hz hm hv
  rw [he,norm_pow,norm_prod] at hl
  simpa only [S,Multiset.map_map,Function.comp_def] using hl

end Directions.Critical.ComplexGap.Fill
