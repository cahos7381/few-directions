/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridCoordinate
public import Grid31.Grid.GridFull

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! The scaled parameter provides both a common chart and two windows. -/

variable {F : Form ℤ} {S : Points} {N : ℕ} {i j o : ℤ × ℤ}

namespace Frame.Scale

variable {f : Frame F} (a : f.Scale o)

theorem second (hi : F.val i.1 i.2 = 0) :
    (a.M:ℤ)*(f.r o-f.r i) = a.param i*(f.A*a.param i+a.U) := by
  have hh := f.difference a.ref hi
  rw [a.recover hi,a.cast_eqn,a.der] at hh
  have hne : (a.g:ℤ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast a.pos.ne')
  apply mul_left_cancel₀ hne
  linear_combination -hh

theorem root (hi : F.val i.1 i.2 = 0) : Root a.M f.A a.U (a.param i) :=
  ⟨f.r o-f.r i,(a.second hi).symm⟩

theorem chart (hn : 2 ≤ N) (hb : F.bounded (N^16)) (hl : Lies F S) (ho : o ∈ S) :
    Chart S a.param a.M N := by
  have hm : a.M ≤ f.m := by
    rw [a.eqn]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos a.pos)
  refine ⟨a.red.pos,hm.trans (f.m_bound hn hb),?_,⟨o,ho,by simp [param]⟩,?_⟩
  · intro i hi j hj he
    apply f.t_inj hl hi hj
    suffices hv : f.t i - f.t o = f.t j - f.t o by omega
    rw [a.recover (hl i hi),a.recover (hl j hj),he]
  · intro i hi j hj he
    exact a.red.spacing (a.root (hl i hi)) (a.root (hl j hj)) he

theorem first_curve (hi : F.val i.1 i.2 = 0) :
    (a.M:ℤ)*i.1 = f.v*f.A*(a.param i)^2 +
      (f.z*a.M*a.g+f.v*a.U)*a.param i + (a.M:ℤ)*o.1 := by
  rw [f.inverse_x i,f.inverse_x o]
  linear_combination
    f.z*(a.M:ℤ)*(a.recover hi) + f.v*(a.second hi)

theorem second_curve (hi : F.val i.1 i.2 = 0) :
    (a.M:ℤ)*i.2 = (-f.u*f.A)*(a.param i)^2 +
      (-f.w*a.M*a.g-f.u*a.U)*a.param i + (a.M:ℤ)*o.2 := by
  rw [f.inverse_y i,f.inverse_y o]
  linear_combination
    -f.w*(a.M:ℤ)*(a.recover hi) - f.u*(a.second hi)

theorem x_window (hl : Lies F S) (hi : Inside N S) :
    Window S a.param Prod.fst a.M N (f.v*f.A)
      (f.z*a.M*a.g+f.v*a.U) ((a.M:ℤ)*o.1) :=
  ⟨fun i h => ⟨(hi i h).1,(hi i h).2.1⟩,fun i h => a.first_curve (hl i h)⟩

theorem y_window (hl : Lies F S) (hi : Inside N S) :
    Window S a.param Prod.snd a.M N (-f.u*f.A)
      (-f.w*a.M*a.g-f.u*a.U) ((a.M:ℤ)*o.2) :=
  ⟨fun i h => (hi i h).2.2,fun i h => a.second_curve (hl i h)⟩

theorem x_profile (hl : Lies F S) (hi : Inside N S) (c : Chart S a.param a.M N)
    (h : f.v ≠ 0) (hf : FewLabels N) (hs : Large N S.card) :
    Nonempty (Profile S a.param Prod.fst N) :=
  (a.x_window hl hi).profile c (mul_ne_zero h f.nz) hf hs

theorem y_profile (hl : Lies F S) (hi : Inside N S) (c : Chart S a.param a.M N)
    (h : f.u ≠ 0) (hf : FewLabels N) (hs : Large N S.card) :
    Nonempty (Profile S a.param Prod.snd N) :=
  (a.y_window hl hi).profile c (mul_ne_zero (neg_ne_zero.mpr h) f.nz) hf hs

end Frame.Scale

theorem parabola_upper {F : Form ℤ} (hd : F.delta = 0) (hf : F.disc ≠ 0)
    (hp : F.primitive) (hb : F.bounded (N^16)) (hn : 1000 ≤ N)
    (hl : FewLabels N) (hS : Inside N S) (he : Lies F S) :
    S.card ≤ 2*count N := by
  by_cases h : 2*count N ≤ S.card
  · have hs : Large N S.card := lt_of_lt_of_le (count_large hn) (Nat.pow_le_pow_left h 2)
    have hpos := count_pos N
    obtain ⟨o,ho⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨f⟩ := Form.frame hd hf
    obtain ⟨a⟩ := f.scale hp (he o ho)
    have c := a.chart (by omega : 2 ≤ N) hb he ho
    by_cases hv : f.v = 0
    · have hu : f.u ≠ 0 := by intro hu;have hh := f.det;simp [hv,hu] at hh
      obtain ⟨p⟩ := a.y_profile he hS c hu hl hs
      exact p.bound c.inj
    obtain ⟨p⟩ := a.x_profile he hS c hv hl hs
    exact p.bound c.inj
  omega

end Directions.Grid
