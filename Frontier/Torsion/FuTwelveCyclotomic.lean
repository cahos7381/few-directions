/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveCoefficients

/-!
# Interpolation and the squaring relation at the missing input minus one
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {m : ℕ} {U : Finset ℂ} {e f u v w x y : ℂ} {F : Form} {σ : ℂ ≃+* ℂ}

def interpolate (u v w a b c : ℂ) : Form :=
  let L := (v-w)*(b-a)
  let R := (v-u)*(b-c)
  ⟨L-R,w*R-u*L,c*L-a*R,w*a*R-u*c*L⟩

theorem interpolate_iff (u v w a b c x y : ℂ) :
    (interpolate u v w a b c).Holds x y ↔
      (x-u)*((v-w)*(b-a))*(y-c)=(x-w)*((v-u)*(b-c))*(y-a) := by
  simp only [interpolate,Form.Holds]
  constructor <;> intro h <;> linear_combination h

theorem shift_root (hm : 0<m) (hs : Shift m σ) (hx : x∈cyc m) (hn : x≠0)
    (he : σ x=x^2) : x^(2*m)=1 := by
  let z := Apex.edge m
  have hz : z^m=1 := (Apex.edge_root hm).pow_eq_one
  have h (k : ℕ) : ∃ τ : ℂ ≃+* ℂ, τ z=z^(2^k) ∧ τ x=x^(2^k) := by
    induction k with
    | zero => exact ⟨RingEquiv.refl ℂ,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨τ,ht,hu⟩ := ih
      exact ⟨τ.trans σ,by rw [RingEquiv.trans_apply,ht,map_pow,hs _ hz,←pow_mul,←pow_succ'],
        by rw [RingEquiv.trans_apply,hu,map_pow,he,←pow_mul,←pow_succ']⟩
  obtain ⟨a,_,b,_,hne,hab⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo
    (f:=fun k : ℕ => z^(2^k)) Set.infinite_univ
    (fun k _ => (mem_roots hm).mpr (by rw [←pow_mul,mul_comm,pow_mul,hz,one_pow]))
    (_root_.Directions.roots m).finite_toSet
  obtain ⟨τ,ht,hu⟩ := h a
  obtain ⟨ρ,hr,hv⟩ := h b
  have ht' := eq_maps hx τ ρ (ht.trans (hab.trans hr.symm))
  rw [hu,hv] at ht'
  have hh (i j : ℕ) (hl : i<j) (hp : x^(2^i)=x^(2^j)) : x^(2*m)=1 := by
    have hw : (2:ℕ)^i < 2^j := pow_lt_pow_right₀ (by decide) hl
    apply torsion_order hm hx (Nat.sub_pos_of_lt hw)
    apply mul_right_cancel₀ (pow_ne_zero (2^i) hn)
    rw [←pow_add,Nat.sub_add_cancel hw.le,one_mul,hp]
  rcases hne.lt_or_gt with hl|hl
  · exact hh _ _ hl ht'
  exact hh _ _ hl ht'.symm

namespace Column
variable (d : Column m F U e f)
include d

theorem cyc_value (hx : x∈cyc m) (he : F.Holds x y) : y∈cyc m := by
  obtain ⟨u,v,w,t,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp d.card
  have hu : u∈({u,v,w,t}:Finset ℂ) := by simp
  have hv : v∈({u,v,w,t}:Finset ℂ) := by simp
  have hw : w∈({u,v,w,t}:Finset ℂ) := by simp
  have ht : ({u,v,w}:Finset ℂ)⊆{u,v,w,t} := by intro i hi;simp at hi ⊢;tauto
  have h : ({u,v,w}:Finset ℂ).card=3 := by simp [h₁,h₂,h₄]
  let a := value F u
  let b := value F v
  let c := value F w
  have ha : a∈cyc m := mem_cyc d.pos (d.power u hu)
  have hb : b∈cyc m := mem_cyc d.pos (d.power v hv)
  have hc : c∈cyc m := mem_cyc d.pos (d.power w hw)
  have hj (i) (hi : i∈({u,v,w}:Finset ℂ)) :
      (interpolate u v w a b c).Holds i (value F i) := by
    rw [interpolate_iff]
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> unfold a b c <;> ring
  have hval := Form.compare (x:=id) Function.injective_id.injOn
    (d.sample.hj.mono (coe_subset.mpr ht)) d.proper.top (by omega) hj
    (fun i hi => d.holds _ (ht hi)) x y he
  rw [interpolate_iff] at hval
  have h₇ := mem_cyc d.pos (d.roots u hu)
  have h₈ := mem_cyc d.pos (d.roots v hv)
  have h₉ := mem_cyc d.pos (d.roots w hw)
  let L := (x-u)*((v-w)*(b-a))
  let R := (x-w)*((v-u)*(b-c))
  have hl : L∈cyc m := mul_mem (sub_mem hx h₇) (mul_mem (sub_mem h₈ h₉) (sub_mem hb ha))
  have hr : R∈cyc m := mul_mem (sub_mem hx h₉) (mul_mem (sub_mem h₈ h₇) (sub_mem hb hc))
  change L*(y-c)=R*(y-a) at hval
  by_cases he' : x=u
  · rw [he'] at he
    rw [d.proper.unique he (d.holds _ hu)]
    exact ha
  have hne : L-R≠0 := by
    intro h'
    rw [←sub_eq_zero.mp h'] at hval
    have hL : L≠0 := mul_ne_zero (sub_ne_zero.mpr he') (mul_ne_zero (sub_ne_zero.mpr h₄)
      (sub_ne_zero.mpr (fun h => h₁ (d.sample.hj hu hv h.symm))))
    exact h₂ (d.sample.hj hu hw (sub_right_injective (mul_left_cancel₀ hL hval).symm))
  have hrep : y=(L*c-R*a)/(L-R) := (eq_div_iff hne).mpr (by linear_combination hval)
  rw [hrep]
  exact (cyc m).div_mem (sub_mem (mul_mem hl hc) (mul_mem hr ha)) (sub_mem hl hr)

end Column
end Panel
end Fu

end Directions.BandGap.Lift
