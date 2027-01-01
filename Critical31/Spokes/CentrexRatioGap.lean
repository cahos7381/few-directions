/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- A quotient of integral powers of q. -/
def QPower (q x : ℝ) : Prop := ∃ m n : ℕ, x*q^m = q^n

namespace QPower

variable {q x y : ℝ}

theorem one (q : ℝ) : QPower q 1 := ⟨0,0,by ring⟩
theorem pow (q : ℝ) (n : ℕ) : QPower q (q^n) := ⟨0,n,by ring⟩
theorem base (q : ℝ) : QPower q q := ⟨0,1,by ring⟩

theorem mul (hx : QPower q x) (hy : QPower q y) : QPower q (x*y) := by
  obtain ⟨m,n,he⟩ := hx
  obtain ⟨i,j,hf⟩ := hy
  exact ⟨m+i,n+j,by rw [pow_add,pow_add,←he,←hf];ring⟩

theorem inv (hx : QPower q x) (hp : 0 < x) : QPower q x⁻¹ := by
  obtain ⟨m,n,he⟩ := hx
  exact ⟨n,m,by rw [←he,inv_mul_cancel_left₀ hp.ne']⟩

theorem div (hx : QPower q x) (hy : QPower q y) (hp : 0 < y) : QPower q (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv hp)

theorem gap (hx : QPower q x) (hy : QPower q y) (hg : 1 < q) (hl : x < y)
    (hu : y < x*q) : False := by
  obtain ⟨m,n,he⟩ := hx
  obtain ⟨i,j,hf⟩ := hy
  have hp := zero_lt_one.trans hg
  apply power_gap hg (m:=n+i) (n:=j+m)
  · rw [pow_add,pow_add,←he,←hf]
    have := mul_lt_mul_of_pos_right hl (mul_pos (pow_pos hp m) (pow_pos hp i))
    linarith
  rw [pow_succ,pow_add,pow_add,←he,←hf]
  have := mul_lt_mul_of_pos_right hu (mul_pos (pow_pos hp m) (pow_pos hp i))
  linarith

end QPower

namespace IndexedSpokes.Rate

variable {C : IndexedSpokes} {q : ℝ} (L : C.Rate q)
include L

theorem in_gap (i : ℤ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : code (u • C.p i + v • C.p (i+1)) ∈ C.D) : QPower q (u/v) := by
  obtain ⟨a,ha,b,hb,he⟩ := C.gap_ratio i hu hv h
  obtain ⟨m,_,rfl⟩ := (L.powers _).repr ha
  obtain ⟨n,_,rfl⟩ := (L.powers _).repr hb
  rw [he]
  exact (QPower.pow _ _).div (QPower.pow _ _) (C.pos hb)

theorem cross_direction (i : ℤ) {z : ℝ} (hz : z ∈ C.A (i+2)) :
    code (((L.r i*z+1-L.t i*L.u (i+1))*L.r (i+1)) • C.p (i+2) +
        L.t i • C.p (i+2+1)) ∈ C.D := by
  have hd := L.sym_diff i (i+2) (by omega) (by have := L.large;omega) (C.one _) hz
  rw [one_smul,←code_smul _ (mul_pos (L.rp i) (L.rp (i+1))).ne'] at hd
  have he : (L.r i*L.r (i+1)) • (z • C.p (i+2)-C.p i) =
      ((L.r i*z+1-L.t i*L.u (i+1))*L.r (i+1)) • C.p (i+2) +
        L.t i • C.p (i+2+1) := by
    have hq : (L.r i*z+1-L.t i*L.u (i+1))*L.r (i+1) =
        (L.r i*z+1)*L.r (i+1) - L.t i*L.t (i+1) := by
      rw [u,sub_mul,mul_assoc,div_mul_cancel₀ _ (L.rp _).ne']
    rw [hq,show i+2+1=i+1+2 by omega,L.recurrence (i+1),show i+1+1=i+2 by omega,
      L.recurrence i]
    module
  rwa [he] at hd

theorem cross_gap (i : ℤ) {m : ℕ} (hz : q^(m+1) ∈ C.A (i+2))
    (hr : QPower q (L.r i)) (hs : QPower q (L.r (i+1))) (ht : QPower q (L.t i)) :
    L.r i * q^m * (q-1) + 1 ≤ L.t i * L.u (i+1) := by
  by_contra! h
  let a := L.r i*q^(m+1)+1-L.t i*L.u (i+1)
  have hl : L.r i*q^m < a := by unfold a;rw [pow_succ];linarith
  have hu : a < L.r i*q^m*q := by unfold a;rw [pow_succ];linarith [L.cross_pos i]
  have hp := mul_pos (L.rp i) (pow_pos L.pos m)
  have hv := L.in_gap (i+2) (mul_pos (hp.trans hl) (L.rp _)) (L.tp i) (L.cross_direction i hz)
  have he : QPower q a := by
    have hm : a = a * L.r (i+1) / L.t i * L.t i / L.r (i+1) := by
      rw [div_mul_cancel₀ _ (L.tp i).ne',mul_div_cancel_right₀ _ (L.rp _).ne']
    exact hm.symm ▸ ((hv.mul ht).div hs (L.rp _))
  exact (hr.mul (QPower.pow _ _)).gap he L.grow hl hu

end IndexedSpokes.Rate

end Directions.Critical
