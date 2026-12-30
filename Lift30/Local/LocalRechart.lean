/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalRestrict
/-!
# Any two realizations over the same field differ by an affine map
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Projective

open Rank LatticeGap

section Algebra

variable {K : Type*} [Field K] {x y u v : K × K}

def rows (x y u v : K × K) : (K × K) × (K × K) :=
  (((y.2*u.1-x.2*v.1)/cross x y,(x.1*v.1-y.1*u.1)/cross x y),
   ((y.2*u.2-x.2*v.2)/cross x y,(x.1*v.2-y.1*u.2)/cross x y))

theorem rows_ne (h : cross x y ≠ 0) (h' : cross u v ≠ 0) :
    (rows x y u v).1.1 * (rows x y u v).2.2 -
    (rows x y u v).1.2 * (rows x y u v).2.1 ≠ 0 := by
  have he : (rows x y u v).1.1 * (rows x y u v).2.2 -
      (rows x y u v).1.2 * (rows x y u v).2.1 = cross u v / cross x y := by
    simp only [rows]
    field_simp
    unfold cross
    ring
  rw [he]
  exact div_ne_zero h' h

theorem rows_action (h : cross x y ≠ 0) (h' : cross u v ≠ 0) (z : K × K) :
    act ⟨rows x y u v,rows_ne h h'⟩ z =
      (cross z y / cross x y) • u + (cross x z / cross x y) • v := by
  ext <;> simp only [act,rows,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,cross] <;> ring

theorem det_sub (a b c : K × K) : Tail.det a b c = cross (b-a) (c-a) := rfl

theorem span_vector {a b : K} {X Y Z U : K × K} (h : Tail.spans a b X Y Z U) :
    U = (a • (Y-X) + b • (Z-X)) + X := by
  ext
  · rw [h.1,Tail.affine]
    simp only [Prod.fst_add,Prod.smul_fst,Prod.fst_sub,smul_eq_mul]
    ring
  rw [h.2,Tail.affine]
  simp only [Prod.snd_add,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
  ring

end Algebra

variable {K : IntermediateField ℚ ℝ} [NumberField K] {p : Profile}
    {Q : ℤ → K × K} {C : Chart} {b : ℂ}

theorem Known.rechart (h : Known K p) (hq : Tail.Represents K.val Q p.V p.U C b) :
    ∃ m : Matrix K, ∀ i, Q i = act m (point K p i) + Q 0 := by
  obtain ⟨C',b',hp⟩ := h.realize
  have h₀ : (0:ℤ) ≠ 1 := by decide
  obtain ⟨m,_,_,ht⟩ := (h.input.third h₀).exists
  have hv {X : ℤ → K × K} {A : Chart} {t : ℂ} (hr : Tail.Represents K.val X p.V p.U A t) :
      Tail.det (X 0) (X 1) (X m) ≠ 0 := by
    intro he
    have hu := hr.turn 0 1 m
    rw [he,map_zero,mul_zero] at hu
    exact ht hu
  have hd := hv hp
  have hd' := hv hq
  have he (i : ℤ) := span_vector ((hq.span _ _ 0 1 m i).mpr
    ((hp.span _ _ 0 1 m i).mp (Tail.span_formula hd _)))
  simp only [det_sub,point_zero,sub_zero] at hd hd' he
  refine ⟨⟨_,rows_ne hd hd'⟩,fun i => ?_⟩
  rw [rows_action hd hd']
  exact he i

omit [NumberField K] in
theorem Known.rechart_ray (h : Known K p) {m : Matrix K}
    (hm : ∀ i, Q i = act m (point K p i) + Q 0) {x y : Tail.Active p.grid → K}
    (hd : Tail.Axis p.grid Q x y) (j : Tail.Active p.grid) :
    Ray (x j,y j) (act m (dir K p j.val)) := by
  obtain ⟨i,l,he,hx,hy⟩ := hd j
  have hv : (x j,y j) = Q i - Q l := Prod.ext hx hy
  rw [hv,hm i,hm l,add_sub_add_right_eq_sub,←act_sub,←he.2]
  exact (h.read he.1).transform m

end Directions.BandGap.Lift.Projective
