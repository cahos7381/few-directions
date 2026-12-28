module

public import Directions.Reduction.JamisonPerspective

/-!
# A repeated value on two tracks yields a prescribed derivative
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hermite

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A : Finset ℂ} {x y z p q a b : ℂ} {t u d h r : ℝ}
  {n m k i j : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]} {Q R : ℝ[X][X]}

def atTime (t : ℝ) (Q : ℝ[X][X]) := Q.map (evalRingHom t)

def level (t : ℝ) (x : ℂ) := (track x).eval t

def frame (S : Finset ℂ) : ℝ[X][X] := ∏ x ∈ S, (X-C (track x))

def rowProd (S : Finset ℂ) (t : ℝ) : ℝ[X] := ∏ x ∈ S, (X-C (level t x))

theorem level_value (Q : ℝ[X][X]) (x : ℂ) (t : ℝ) :
    (atTime t Q).eval (level t x) = (Q.eval (track x)).eval t :=
  eval_map_apply (evalRingHom t) _

theorem specialize (Q : ℝ[X][X]) (F : ℝ[X]) (t : ℝ) :
    (atTime t Q).eval (F.eval t) = (Q.eval F).eval t :=
  eval_map_apply (evalRingHom t) _

theorem frame_at (S : Finset ℂ) (t : ℝ) : atTime t (frame S) = rowProd S t := by
  simp [atTime,frame,rowProd,Polynomial.map_prod,Polynomial.map_sub,level]

theorem twins (hne : F ≠ G) (he : Q.eval F = Q.eval G) :
    ∃ R, Q = C (Q.eval F)+(X-C F)*((X-C G)*R) := by
  obtain ⟨A,ha⟩ := X_sub_C_dvd_sub_C_eval (a:=F) (p:=Q)
  have hb : X-C G ∣ A := by
    apply dvd_iff_isRoot.mpr
    change A.eval G = 0
    have hh := congrArg (Polynomial.eval G) ha
    rw [eval_sub,eval_C,he,sub_self,eval_mul,eval_sub,eval_X,eval_C] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hne.symm)
  obtain ⟨R,rfl⟩ := hb
  exact ⟨R,by rw [← ha];ring⟩

theorem flat (hne : F ≠ G) (he : Q.eval F = Q.eval G) (ht : F.eval t = G.eval t) :
    (derivative (atTime t Q)).eval (F.eval t) = 0 := by
  obtain ⟨R,hr⟩ := twins hne he
  rw [hr]
  simp [atTime,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    derivative_mul,eval_add,eval_mul,eval_sub,ht]

theorem frame_eval (P : Finset ℂ) (x y : ℂ) :
    (frame ((P.erase x).erase y)).eval (track x) = rest P x y := by
  simp only [frame,eval_prod,eval_sub,eval_X,eval_C,rest]

theorem twin_eval (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    let B := frame ((P.erase x).erase y)
    (Q*B^2).eval (track x) = (Q*B^2).eval (track y) := by
  dsimp
  rw [eval_mul,eval_pow,eval_mul,eval_pow,hq.2 _ hx,hq.2 _ hy,frame_eval,
    erase_right_comm,frame_eval,← mul_pow,← mul_pow]
  have h1 := fundamental hp hx
  have h2 := fundamental hp hy
  rw [peel hy hne,← mul_assoc] at h1
  rw [peel hx hne.symm,← mul_assoc,← neg_sub (track x),mul_neg,← neg_mul] at h2
  have hn : track x-track y ≠ 0 := by
    intro h
    rw [h,mul_zero] at h1
    exact packet_ne _ h1.symm
  rw [mul_right_cancel₀ hn (h1.trans h2.symm),neg_sq]

theorem rowProd_value (P : Finset ℂ) (x y : ℂ) (t : ℝ) :
    (rowProd ((P.erase x).erase y) t).eval (level t x) = (rest P x y).eval t := by
  rw [← frame_at,level_value,frame_eval]

theorem pair_flat (hp : Regular P) (hq : Table P Q)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (ht : slope x y = t) :
    let B := rowProd ((P.erase x).erase y) t
    (derivative (atTime t Q * B^2)).eval (level t x) = 0 := by
  have hn : track x ≠ track y := by
    intro he
    have h := fundamental hp hx
    rw [peel hy hne,he,sub_self,mul_zero,mul_zero] at h
    exact packet_ne _ h.symm
  have he := flat hn (twin_eval hp hq hx hy hne) ((collision (hp.re_ne hx hy hne)).mpr ht)
  dsimp
  rw [← frame_at,atTime,atTime]
  rw [atTime,Polynomial.map_mul,Polynomial.map_pow] at he
  exact he

end Hermite

end Directions
