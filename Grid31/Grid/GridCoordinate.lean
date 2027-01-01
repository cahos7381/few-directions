/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Translate at one lattice point, then compress the common divisor. -/

variable {F : Form ℤ} {S : Points} {N : ℕ} {i j o : ℤ × ℤ}

namespace Frame

variable (f : Frame F)

def t (i : ℤ × ℤ) := f.u*i.1 + f.v*i.2

def r (i : ℤ × ℤ) := f.w*i.1 + f.z*i.2

def B (o : ℤ × ℤ) := 2*f.A*f.t o + f.D

theorem inverse_x (i : ℤ × ℤ) : i.1 = f.z*f.t i - f.v*f.r i := by
  unfold t r
  linear_combination -i.1*f.det

theorem inverse_y (i : ℤ × ℤ) : i.2 = f.u*f.r i - f.w*f.t i := by
  unfold t r
  linear_combination -i.2*f.det

theorem evaluate (i : ℤ × ℤ) :
    F.val i.1 i.2 = f.A*(f.t i)^2 + f.D*f.t i + F.f + f.C*f.r i := by
  rw [Form.val,f.aa,f.bb,f.cc,f.d_eq,f.e_eq]
  unfold t r
  ring

theorem difference (ho : F.val o.1 o.2 = 0) (hi : F.val i.1 i.2 = 0) :
    (f.t i-f.t o) * (f.A*(f.t i-f.t o)+f.B o) = f.C*(f.r o-f.r i) := by
  unfold B
  linear_combination f.evaluate o - f.evaluate i + hi - ho

theorem t_inj (hl : Lies F S) : Set.InjOn f.t ↑S := by
  intro i hi j hj ht
  have hr : f.r j-f.r i = 0 := by
    apply mul_left_cancel₀ (show f.C ≠ 0 from f.pos.ne')
    rw [mul_zero,← f.difference (hl j hj) (hl i hi),ht,sub_self,zero_mul]
  have hr' := sub_eq_zero.mp hr
  apply Prod.ext
  · rw [f.inverse_x i,f.inverse_x j,ht,hr']
  · rw [f.inverse_y i,f.inverse_y j,ht,hr']

theorem regular (hp : F.primitive) (ho : F.val o.1 o.2 = 0) :
    Regular f.m f.A (f.B o) := by
  intro p hpr hpm hpA hpB
  have hpC : (p:ℤ) ∣ f.C := by
    rw [← f.cast_m]
    exact Int.natCast_dvd_natCast.mpr hpm
  have hpD : (p:ℤ) ∣ f.D := (dvd_add_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right hpA (2:ℤ)) (f.t o))).mp hpB
  have hpf : (p:ℤ) ∣ F.f := by
    have hv : (p:ℤ) ∣ f.A*(f.t o)^2 + f.D*f.t o + F.f + f.C*f.r o := by
      rw [← f.evaluate,ho]
      exact dvd_zero _
    apply (dvd_add_right (dvd_add (dvd_mul_of_dvd_left hpA ((f.t o)^2))
      (dvd_mul_of_dvd_left hpD (f.t o)))).mp
    exact (dvd_add_left (dvd_mul_of_dvd_left hpC (f.r o))).mp hv
  apply hp p hpr _ _ _ _ _ hpf
  · rw [f.aa];exact dvd_mul_of_dvd_left hpA _
  · rw [f.bb];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpA _) _) _
  · rw [f.cc];exact dvd_mul_of_dvd_left hpA _
  · rw [f.d_eq];exact dvd_add (dvd_mul_of_dvd_right hpD _) (dvd_mul_of_dvd_right hpC _)
  · rw [f.e_eq];exact dvd_add (dvd_mul_of_dvd_right hpD _) (dvd_mul_of_dvd_right hpC _)

/-- Data after compression at a reference point. -/
structure Scale (o : ℤ × ℤ) where
  g : ℕ
  M : ℕ
  U : ℤ
  pos : 0 < g
  eqn : f.m = g^2*M
  der : f.B o = g*U
  red : Reduced M f.A U
  reg : Regular f.m f.A (f.B o)
  ref : F.val o.1 o.2 = 0

theorem scale (hp : F.primitive) (ho : F.val o.1 o.2 = 0) :
    Nonempty (f.Scale o) := by
  obtain ⟨g,M,U,hg,hm,hu,hr,_⟩ := compress f.m_pos (f.regular hp ho)
  exact ⟨⟨g,M,U,hg,hm,hu,hr,f.regular hp ho,ho⟩⟩

namespace Scale

variable {f : Frame F} (a : f.Scale o)

def param (i : ℤ × ℤ) := (f.t i-f.t o)/a.g

theorem cast_eqn : f.C = (a.g:ℤ)^2 * a.M := by
  rw [← f.cast_m,a.eqn,Nat.cast_mul,Nat.cast_pow]

theorem recover (hi : F.val i.1 i.2 = 0) :
    f.t i-f.t o = a.g*a.param i := by
  have hr : Root f.m f.A (f.B o) (f.t i-f.t o) := by
    rw [Root,f.cast_m,f.difference a.ref hi]
    exact dvd_mul_right ..
  have hd : a.g^2 ∣ f.m := ⟨_,a.eqn⟩
  exact (Int.mul_ediv_cancel' (common_dvd a.pos hd ⟨_,a.der⟩
    a.reg hr)).symm

end Scale

end Frame

end Directions.Grid
