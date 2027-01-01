/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgShift
public import Mixed31.Algebraic.MixAlgShell

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Padding phase-compressed columns inside a bounded enlargement of the word ball. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Shape
variable {D j f w : ℕ} {Q : Fin D → ℂˣ} {T E : Finset ℂ} {a y : ℂ} {κ : ℝ}

theorem start_sequence (hx : x∈levels Q m) (hu : x*u∈levels Q m)
    (ht : y∈levels Q n) (R : ℕ) :
    ∀ i≤R,x^R*y*u^i∈levels Q (n+m*R) := by
  intro i hi
  have hpow {b : ℂ} (hb : b∈levels Q m) (s : ℕ) : b^s∈levels Q (m*s) := by
    rw [levels_eq,pow_mul]
    rw [levels_eq] at hb
    exact pow_mem_pow hb
  have h := multiply ht (multiply (hpow hx (R-i)) (hpow hu i))
  rw [←Nat.left_distrib,Nat.sub_add_cancel hi,mul_pow,←mul_assoc (x^_),←pow_add,
    Nat.sub_add_cancel hi,mul_comm y,mul_right_comm] at h
  exact h

theorem Shift.pay {v : Fin r → ℂ} (B : Shift u f v w)
    (hx : x≠0) (ha : 0<h) {z t : ℂ}
    (ht : 1/(x^B.R*t)=(u^j*a)*z)
    (hr : B.R≤j) (hz : z∈phases f)
    (hs : ∀ e≤j,∀ b,Step A (A.card/(B.R*h)) (u^e*((a*(x*u)^B.R)*B.basis b)))
    (i : Fin r) : Step A (A.card/h) (v i/t) := by
  have he : v i/t=(x^B.R*(u^j*a))*(z*v i) := by
    rw [show x^B.R*(u^j*a)*(z*v i)=x^B.R*((u^j*a)*z)*v i by ring,←ht]
    rw [div_mul_eq_div_div,←mul_div_assoc,mul_one_div_cancel (pow_ne_zero _ hx),one_div,mul_comm,
      div_eq_mul_inv]
  rw [he]
  apply word_step (B.word i z hz) _ ha
  intro p hp
  obtain ⟨b,e,he,rfl⟩ := B.letter p hp
  have hE : x^B.R*(u^j*a)*(u^e*B.basis b)=u^(j-B.R+e)*((a*(x*u)^B.R)*B.basis b) := by
    rw [pow_add,mul_pow]
    nth_rw 1 [show u^j=u^(j-B.R)*u^B.R by rw [←pow_add,Nat.sub_add_cancel hr]]
    ring
  rw [hE]
  exact hs _ (by omega) b

variable (F : Data S Q r) (B : Shift u f F.w w)

def buffer (m : ℕ) := F.m+1+m*B.R+m

theorem traces (hx : x∈levels Q m) (hu : x*u∈levels Q m)
    (hp : ∀ z∈phases f,x*z∈levels Q m) (hi : Infinite u) (hf : 0<f)
    (j : ℕ) (hh : 0<h) :
    ∃ E : Finset ℂ,∃ l : ℂ → ℕ,∃ Y : Finset ℂ,
      (E.card:ℝ)≤(size Q (j+1)-size Q j)*size Q (buffer F B m) ∧
      (∀ y∈E,1≤l y) ∧ (∑ y∈E,(l y:ℝ))≤size Q (j+buffer F B m)/f ∧
      0∈Y ∧ log Y.card≤∑ y∈E,(w:ℝ)*log (digits (B.R*(F.c*h)) u (l y)).card ∧
      Inner S Q j h Y := by
  let e := F.m+1+m*B.R
  let W := levels Q (j+e)
  have hx₀ := Wulff.nonzero hx
  have hu₀ : u≠0 := right_ne_zero_of_mul (Wulff.nonzero hu)
  obtain ⟨E,l,a,he,hl,hs,hc⟩ :=
    phase_runs hu₀ hi hf (T:=W) (fun _ h => Wulff.nonzero h) B.R
  have hc₀ := Nat.mul_pos F.pos hh
  have hh' : 2≤B.R*(F.c*h) := B.pos.trans (Nat.le_mul_of_pos_right _ hc₀)
  obtain ⟨Y,h₀,hY,hb⟩ := atomic E u B.basis (fun y => a y*(x*u)^B.R) l hh'
  refine ⟨E,l,Y,(Nat.cast_le.mpr he).trans (tip_bound hx hu e j),hl,?_,h₀,hY,F.inner ?_⟩
  · have hsum := (Nat.mul_le_mul_left f hs).trans (orbit_bound hf hx₀ hp (j+e))
    rw [le_div_iff₀ (by positivity),mul_comm,
      ←Nat.cast_sum,←Nat.cast_mul]
    unfold size buffer
    rw [←Nat.add_assoc j]
    exact Nat.cast_le.mpr hsum
  intro z hz
  obtain ⟨⟨i,t⟩,ht,rfl⟩ := mem_image.mp hz
  have hmem := start_sequence hx hu (mem_product.mp ht).2 B.R
  rw [show F.m+(j+1)+m*B.R=j+e by unfold e;omega] at hmem
  obtain ⟨y,hy,k,hk,hr,z,hz,ht⟩ := hc _ hmem
  exact B.pay hx₀ hc₀ ht hr hz (fun _ he b => hb y hy _ (he.trans_lt hk) b) i

end MixedMahler

end ComplexGap

end Directions.Critical
