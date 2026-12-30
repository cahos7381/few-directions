module

public import Addenda.Configurations.OddSpanTrim

/-!
# The two runs of a shortened punctured polygon have exactly the prescribed bands
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem key_of_step (hN : 3≤N) (h : admissibleStep w r N) :
    ∃ i∈holeKeys r N, w=Margin.base N^i ∨ w=(Margin.base N^i)⁻¹ := by
  obtain ⟨hw,ha⟩ := h
  have hp : 0<N := by omega
  obtain ⟨i,hi,hl,he⟩ := half_index hp hw.pow_eq_one (hw.pow_ne_one_of_pos_of_lt (by decide) hN)
  refine ⟨i,hole_key.mpr ⟨hi,hl,((base_prim hp).pow_iff_coprime hp i).mp ?_,
    (integer_odd hp hl.le).mp ?_⟩,he⟩
  · rcases he with rfl|rfl
    · exact hw
    rwa [IsPrimitiveRoot.inv_iff] at hw
  rcases he with rfl|rfl
  · exact ha
  rwa [angle,abs_arg_inv] at ha

structure Piece (w : ℂ) (q e N : ℕ) : Prop where
  start : 3≤q
  gap : 2*e+4<2*q
  host : 4*q+2*e<N
  step : admissibleStep w (q+e) N

theorem local_inj (hd : Distinct w N) (hw : w≠0) (h₁ : i<j+N) (h₂ : j< i+N)
    (h : w^i=w^j) : i=j := by
  by_contra hn
  have tr {a b : ℕ} (ha : a<b) (hb : b<a+N) (he : w^a=w^b) : False := by
    apply hd (b-a) (by omega) (by omega)
    apply mul_right_cancel₀ (pow_ne_zero a hw)
    rw [←pow_add,Nat.sub_add_cancel ha.le,one_mul,he]
  exact (lt_or_gt_of_ne hn).elim (fun h' => tr h' h₂ h) (fun h' => tr h' h₁ h.symm)

variable (o : Piece w q e N)
include o

theorem Piece.pos : 0<N := by have := o.host;omega
theorem Piece.unit : ‖w‖=1 := o.step.1.norm'_eq_one o.pos.ne'
theorem Piece.nz : w≠0 := unit_ne o.unit
theorem Piece.long : Distinct w N := large_step o.step.1 le_rfl

theorem Piece.square : Distinct (w^2) (2*(q+e)+1) := by
  have hq := o.start
  have hn := o.host
  obtain ⟨i,hi,-⟩ := key_of_step (by omega : 3≤N) o.step
  obtain ⟨-,hl,-,hh⟩ := hole_key.mp hi
  intro j hj hb he
  rw [←pow_mul] at he
  have hd := o.step.1.dvd_of_pow_eq_one _ he
  have hm := Nat.le_of_dvd (by omega : 0<2*j) hd
  rcases Nat.even_or_odd N with h|h
  · rw [Nat.even_iff] at h
    have := Nat.mul_le_mul_left (2*(q+e)+1) (show 2≤N-2*i by omega)
    omega
  have hc : N.Coprime 2 := Nat.coprime_two_right.mpr h
  have := Nat.le_of_dvd hj (hc.dvd_of_dvd_mul_left hd)
  omega

theorem Piece.apart : apart (w^2) (w^(2*e+3)) (q+1) q := by
  have ht := o.host
  intro i hi j hj he
  rw [←pow_mul,←pow_mul,←pow_add] at he
  have := o.long.inj o.nz (by omega) (by omega) he
  omega

theorem Piece.circle : UnitSet (trim w q e) :=
  arc_unit (by rw [norm_pow,o.unit,one_pow]) (by rw [norm_pow,o.unit,one_pow]) _ _

theorem Piece.size : (trim w q e).card=2*q+1 := by
  rw [trim,twin_card o.square (pow_ne_zero _ o.nz) (pow_ne_zero _ o.nz) (by omega) (by omega) o.apart]
  omega

theorem Piece.labels : products (trim w q e)=
    Shapes.tile (w^2) (w^2) (2*(q+e)) ∪ Shapes.tile (w^2) (w^(2*e+3)) (2*q) := by
  have hq := o.start
  have hk := o.gap
  have h : (w^(2*e+3))^2=(w^2)^(2*e+3) := by rw [←pow_mul,mul_comm,pow_mul]
  rw [trim,twin_bands o.circle o.square (pow_ne_zero _ o.nz) (pow_ne_zero _ o.nz)
    (by omega) (by omega) (by omega) (by omega) o.apart,regroup,
    merge h (by omega) (by omega) (by omega) (by omega),
    show 2*e+3+2*q-3=2*(q+e) by omega,show q+1+q-1=2*q by omega]

theorem Piece.disjoint :
    Disjoint (Shapes.tile (w^2) (w^2) (2*(q+e))) (Shapes.tile (w^2) (w^(2*e+3)) (2*q)) := by
  have hn := o.host
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i,hi,rfl⟩ := mem_tile.mp hz
  obtain ⟨j,hj,h⟩ := mem_tile.mp hz'
  rw [←pow_succ',←pow_mul,←pow_mul,←pow_add] at h
  have := local_inj o.long o.nz (by omega) (by omega) h
  omega

theorem Piece.count : (products (trim w q e)).card=4*q+2*e := by
  have hz := pow_ne_zero 2 o.nz
  rw [o.labels,card_union_of_disjoint o.disjoint,tile_size o.square hz hz (by omega),
    tile_size o.square hz (pow_ne_zero _ o.nz) (by omega)]
  omega

theorem Piece.bounds (hz : z∈products (trim w q e)) :
    ∃ i, 2≤ i ∧ i≤4*(q+e)+1 ∧ w^i=z := by
  rw [o.labels] at hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_tile.mp h
    exact ⟨2*(i+1),by omega,by omega,by rw [pow_mul,pow_succ']⟩
  obtain ⟨i,hi,rfl⟩ := mem_tile.mp h
  exact ⟨2*e+3+2*i,by omega,by omega,by rw [pow_add,pow_mul]⟩

end Turn.Span

end Directions
