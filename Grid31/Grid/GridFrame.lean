/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridCompress

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Primitive square direction and unimodular frame for an integer parabola. -/

variable {F : Form ℤ} {N : ℕ}

theorem primitive_pair {a b : ℤ} (ha : a ≠ 0) :
    ∃ h u v : ℤ, h ≠ 0 ∧ a = h*u ∧ b = h*v ∧ IsCoprime u v := by
  have hp := Int.gcd_pos_of_ne_zero_left b ha
  have hu := Int.gcd_dvd_left a b
  have hv := Int.gcd_dvd_right a b
  refine ⟨(a.gcd b:ℤ),_,_,by omega,(Int.mul_ediv_cancel' hu).symm,
    (Int.mul_ediv_cancel' hv).symm,?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_div hu hv,Int.natAbs_natCast,Nat.div_self hp]

theorem Form.square (hd : F.delta = 0) :
    ∃ A u v : ℤ, IsCoprime u v ∧ F.a = A*u^2 ∧ F.b = 2*A*u*v ∧ F.c = A*v^2 := by
  unfold Form.delta at hd
  by_cases ha : F.a = 0
  · have hb : F.b = 0 := sq_eq_zero_iff.mp (by simpa [ha] using hd)
    exact ⟨F.c,0,1,⟨0,1,by norm_num⟩,by simp [ha],by simp [hb],by simp⟩
  obtain ⟨h,u,v,hh,hu,hv,hp⟩ := primitive_pair (a:=2*F.a) (b:=F.b)
    (mul_ne_zero (by decide) ha)
  have hz : u ≠ 0 := by intro hz;rw [hz,mul_zero] at hu;exact ha (by omega)
  have h₁ : 2*F.a*v = F.b*u := by rw [hu,hv];ring
  have h₂ : F.b*v = 2*F.c*u := by
    apply mul_left_cancel₀ hh
    linear_combination hd - F.b*hv + 2*F.c*hu
  have h₃ : F.a*v^2 = F.c*u^2 := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination v*h₁ + u*h₂
  have hdv : u^2 ∣ F.a := hp.pow_left.pow_right.dvd_of_dvd_mul_right
    (show u^2 ∣ F.a * v^2 by rw [h₃];exact dvd_mul_left ..)
  obtain ⟨A,hA⟩ := hdv
  have ha' : F.a = A*u^2 := by rw [hA,mul_comm]
  refine ⟨A,u,v,hp,ha',?_,?_⟩
  · apply mul_right_cancel₀ hz
    linear_combination 2*v*ha' - h₁
  · apply mul_right_cancel₀ (pow_ne_zero 2 hz)
    linear_combination v^2*ha' - h₃

/-- A unimodular frame with positive coefficient of the second coordinate. -/
structure Frame (F : Form ℤ) where
  A : ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  z : ℤ
  nz : A ≠ 0
  det : u*z-v*w = 1
  aa : F.a = A*u^2
  bb : F.b = 2*A*u*v
  cc : F.c = A*v^2
  pos : 0 < u*F.e-v*F.d

theorem Form.frame (hd : F.delta = 0) (hn : F.disc ≠ 0) :
    Nonempty (Frame F) := by
  obtain ⟨A,u,v,⟨z,t,ht⟩,ha,hb,hc⟩ := Form.square hd
  have he : F.disc = -A*(u*F.e-v*F.d)^2 := by
    rw [Form.disc,ha,hb,hc]
    ring
  have hA : A ≠ 0 := by intro h;apply hn;simp [he,h]
  have hC : u*F.e-v*F.d ≠ 0 := by intro h;apply hn;simp [he,h]
  rcases hC.lt_or_gt with h|h
  · exact ⟨⟨A,-u,-v,t,-z,hA,by linear_combination ht,by simpa,by
      rw [hb];ring,by simpa,by linarith⟩⟩
  exact ⟨⟨A,u,v,-t,z,hA,by linear_combination ht,ha,hb,hc,h⟩⟩

namespace Frame

variable (f : Frame F)

def C := f.u*F.e-f.v*F.d

def D := F.d*f.z-F.e*f.w

def m := f.C.natAbs

theorem cast_m : (f.m:ℤ) = f.C := Int.natAbs_of_nonneg f.pos.le

theorem m_pos : 0 < f.m := Int.natAbs_pos.mpr f.pos.ne'

theorem d_eq : F.d = f.u*f.D + f.w*f.C := by
  unfold C D
  linear_combination -F.d*f.det

theorem e_eq : F.e = f.v*f.D + f.z*f.C := by
  unfold C D
  linear_combination -F.e*f.det

theorem m_bound (hn : 2 ≤ N) (hb : F.bounded (N^16)) : f.m ≤ N^40 := by
  obtain ⟨ha,_,hc,hd,he,_⟩ := hb
  have hA := Int.natAbs_pos.mpr f.nz
  rw [f.aa,Int.natAbs_mul,Int.natAbs_pow] at ha
  rw [f.cc,Int.natAbs_mul,Int.natAbs_pow] at hc
  have hu : f.u.natAbs ≤ N^16 := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ hA).trans ha)
  have hv : f.v.natAbs ≤ N^16 := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ hA).trans hc)
  have hh := Int.natAbs_sub_le (f.u*F.e) (f.v*F.d)
  rw [Int.natAbs_mul,Int.natAbs_mul] at hh
  refine le_trans (hh.trans (Nat.add_le_add (Nat.mul_le_mul hu he) (Nat.mul_le_mul hv hd))) ?_
  rw [← two_mul,← pow_add]
  calc
    _ ≤ N*N^(16+16) := Nat.mul_le_mul_right _ hn
    _ = N^33 := (pow_succ' N 32).symm
    _ ≤ N^40 := Nat.pow_le_pow_right (by omega) (by decide)

end Frame

end Directions.Grid
