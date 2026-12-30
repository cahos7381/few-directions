module

public import Lift30.Background.Structure.BorderAnglePair

/-!
# Two symmetric bands exactly fill the shifted direction set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem even_list (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q)) :
    x∈products (staggered g q) ↔ ∃ i, 1≤ i ∧ i<2*q ∧ (x=g^i ∨ x=-(g^i)) := by
  rw [staggered_labels hg hq hd,mem_union,mem_first,mem_tile]
  constructor
  · rintro (⟨i,hi,hl,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨i,hi,by omega,.inl rfl⟩
    exact ⟨i+1,by omega,by omega,.inr (by rw [neg_mul,pow_succ'])⟩
  rintro ⟨i,hi,hl,rfl|rfl⟩
  · exact .inl ⟨i,hi,by omega,rfl⟩
  exact .inr ⟨i-1,by omega,by rw [neg_mul,←pow_succ',Nat.sub_add_cancel hi]⟩

theorem even_bands (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q)) :
    Band (products (staggered g q)) (-(g^q)) g (q-1) ∧
    Band (products (staggered g q)) (g^q) g (q-1) := by
  have hu : UnitSet (products (staggered g q)) := prod_unit (staggered_unit hg)
  have hf : Distinct g (2*(q-1)+1) := fun i hi hl => hd.weaken _ hi (by omega)
  constructor
  · refine ⟨hu,hg,hf,?_,?_⟩
    · intro i hi
      rw [neg_mul,←pow_add]
      exact (even_list hg hq hd).mpr ⟨_,by omega,by omega,.inr rfl⟩
    intro i hi
    rw [neg_mul,←backward_pow hg (by omega)]
    exact (even_list hg hq hd).mpr ⟨_,by omega,by omega,.inr rfl⟩
  refine ⟨hu,hg,hf,?_,?_⟩
  · intro i hi
    rw [←pow_add]
    exact (even_list hg hq hd).mpr ⟨_,by omega,by omega,.inl rfl⟩
  intro i hi
  rw [←backward_pow hg (by omega)]
  exact (even_list hg hq hd).mpr ⟨_,by omega,by omega,.inl rfl⟩

theorem even_bound (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q))
    (h : EvenPair g q) : (q:ℝ)*angle g<pi := by
  obtain ⟨o,o'⟩ := even_bands hg hq hd
  have ht := o.pos 1 (by omega)
  rw [pow_one] at ht
  have hh := o.other (by rw [neg_neg];exact o') hd (by omega) h ht
    (by rw [mul_div_cancel_left₀ _ o.nz])
  have hv : 0<g.re := (abs_nonneg _).trans_lt (hh 2 (by omega) (by omega))
  obtain ⟨ha,hb⟩ := hd.weaken.range hg (by omega)
  rw [←cos_angle hg,←Real.cos_pi_div_two] at hv
  have h₂ : 2*angle g<pi := by
    have := (cos_order ha.le hb.le (by positivity) (by linarith [Real.pi_pos])).mp hv
    linarith
  have h₃ := narrow_bound hg ha h₂ (by omega) hh
  rwa [show ((q-1:ℕ):ℝ)+1=(q:ℝ) by exact_mod_cast (show q-1+1=q by omega)] at h₃

theorem even_close (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q))
    (hh : (q:ℝ)*angle g<pi) : EvenPair g q := by
  obtain ⟨o,-⟩ := even_bands hg hq hd
  have ht := o.pos 1 (by omega)
  have hn := o.off (by decide : 1≤1) (by omega)
  rw [pow_one] at ht hn
  apply near_of_max o.unit o.mid ht hn.symm
  intro z hz he
  rw [mul_div_cancel_left₀ _ o.nz]
  have hc := pow_ne_zero q (unit_ne hg)
  obtain ⟨ha,-⟩ := hd.weaken.range hg (by omega)
  obtain ⟨r,hr,hl,hz'⟩ := (even_list hg hq hd).mp hz
  obtain ⟨i,hi,h⟩ := strip_cover (r:=r) (k:=q) (l:=q-1) hg (by omega) (by omega)
  rcases hz' with rfl|rfl
  · rcases h with h|h
    · rw [h,div_neg_eq_neg_div,mul_div_cancel_left₀ _ hc,neg_re]
      exact negative_arc hg ha hh (by omega)
    rw [h,div_neg_eq_neg_div,mul_div_cancel_left₀ _ hc,neg_re,conj_re]
    exact negative_arc hg ha hh (by omega)
  have hv : 1≤ i := by
    by_contra ht'
    have hi' : i=0 := by omega
    apply he
    rcases h with h|h <;> simp [hi'] at h <;> rw [h]
  have hx := positive_arc hg ha hh hv (by omega)
  rcases h with h|h
  · rw [neg_div_neg_eq,h,mul_div_cancel_left₀ _ hc];exact hx
  rw [neg_div_neg_eq,h,mul_div_cancel_left₀ _ hc,conj_re];exact hx

theorem even_window (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q)) :
    EvenPair g q ↔ (q:ℝ)*angle g<pi :=
  ⟨even_bound hg hq hd,even_close hg hq hd⟩

end Turn.Margin

end Directions
