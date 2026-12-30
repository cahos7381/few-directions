/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfPrimeOrders

/-!
# A projectivity through two equilateral torsion triples
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {k h m : ℕ} {x y z u b w : ℂ} {q r : Γ} {F : Form}

theorem mixed_pair (hf : F.Proper) (ho : F.Holds 1 1) (he : F.Holds x u) (hx : v x=1)
    (hl : v (x-1)<v (u-1)) : F.Mixed := by
  unfold Form.Holds at ho he
  unfold Form.Proper at hf
  constructor
  · by_contra! hn
    rw [hn.1,hn.2,zero_mul] at hf
    rw [hn.1,hn.2,zero_mul,zero_add,add_zero,mul_one,mul_one] at ho
    have hb : F.b≠0 := fun g => hf (by rw [g,zero_mul])
    rw [hn.1,hn.2,zero_mul,zero_add,add_zero,←ho] at he
    exact hl.ne (by rw [mul_left_cancel₀ hb he])
  by_contra! hn
  rw [hn.1,hn.2,zero_mul] at hf
  rw [hn.1,hn.2,add_zero,zero_mul,zero_add,mul_one,mul_one] at ho
  have ha : F.a≠0 := fun g => hf (by rw [g,zero_mul])
  rw [hn.1,hn.2,add_zero,zero_mul,zero_add,←ho,mul_assoc] at he
  have hh := mul_left_cancel₀ ha (he.trans (mul_one _).symm)
  exact hl.ne (by rw [←one_mul (v (u-1)),←hx,←map_mul,mul_sub,hh,mul_one,v.map_sub_swap])

theorem triple (hh : 0<h) (hx : x∈roots h) (hy : y∈roots h) (hu : u∈roots h) (hb : b∈roots h)
    (h₀ : 0<q) (h₁ : q<r) (hx' : v (x-1)=q) (hy' : v (y-1)=q) (hxy : v (x-y)=q)
    (hu' : v (u-1)=r) (hb' : v (b-1)=r) (hub : v (u-b)=r) : Realizes v h 3 := by
  have hn {x y : ℂ} {t : Γ} (h : v (x-y)=t) (ht : 0<t) : x≠y := by
    rintro rfl;rw [sub_self,map_zero] at h;exact ht.ne h
  have hp := h₀.trans h₁
  have ha : Dyad.Quad x y 1 u b 1 := by unfold Dyad.Quad;ring
  obtain ⟨F,hf,ho,h₂,h₃,_⟩ := ha.interpolate (hn hx' h₀).symm (hn hy' h₀).symm (hn hxy h₀)
    (hn hu' hp).symm (hn hb' hp).symm (hn hub hp)
  have hm := mixed_pair hf ho h₂ (valroot v hh hx) (by rw [hx',hu'];exact h₁)
  let P : Finset (ℂ × ℂ) := {(1,1),(x,u),(y,b)}
  have hs : Sample P Prod.fst Prod.snd h F := by
    have hg (t) (ht : t∈P) : F.Holds t.1 t.2 ∧ t.1∈roots h ∧ t.2∈roots h := by
      simp only [P,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact ⟨ho,one_mem_roots hh,one_mem_roots hh⟩
      · exact ⟨h₂,hx,hu⟩
      exact ⟨h₃,hy,hb⟩
    refine ⟨?_,?_,fun _ h => (hg _ h).2.1,fun _ h => (hg _ h).2.2,hf,hm,fun _ h => (hg _ h).1⟩
    · intro i hi j hj he;exact Prod.ext he (hf.unique (hg i hi).1 (by rw [he];exact (hg j hj).1))
    intro i hi j hj he;exact Prod.ext (hf.inject (hg i hi).1 (by rw [he];exact (hg j hj).1)) he
  refine ⟨P,F,?_,hs,?_⟩
  · exact card_eq_three.mpr ⟨(1,1),(x,u),(y,b),fun g => hn hx' h₀ (Prod.mk.inj g).1.symm,
      fun g => hn hy' h₀ (Prod.mk.inj g).1.symm,fun g => hn hxy h₀ (Prod.mk.inj g).1,rfl⟩
  have he₁ : Dyad.SameRatio v (q/r) (1,1) (x,u) := by
    change v (1-x)=q/r*v (1-u)
    rw [v.map_sub_swap,v.map_sub_swap 1 u,hx',hu',div_mul_cancel₀ _ hp.ne']
  have he₂ : Dyad.SameRatio v (q/r) (1,1) (y,b) := by
    change v (1-y)=q/r*v (1-b)
    rw [v.map_sub_swap,v.map_sub_swap 1 b,hy',hb',div_mul_cancel₀ _ hp.ne']
  have he₃ : Dyad.SameRatio v (q/r) (x,u) (y,b) := by
    change v (x-y)=q/r*v (u-b)
    rw [hxy,hub,div_mul_cancel₀ _ hp.ne']
  intro t ht
  refine ⟨q/r,div_pos h₀ hp,(div_lt_one₀ hp).mpr h₁,?_⟩
  intro j hj
  change Dyad.SameRatio v (q/r) t j
  simp only [P,mem_insert,mem_singleton] at ht hj
  rcases ht with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact Dyad.SameRatio.refl _ | assumption | apply Dyad.SameRatio.symm;assumption

theorem powers_triple (hh : 0<h) (hw : IsPrimitiveRoot w 3) (ha : w∈roots h) (hz : z∈roots h)
    (hl : v (w-1)<v (z-1)) (he : v (z^2-1)=v (z-1)) : Realizes v h 3 := by
  have hn := hw.ne_one (by decide)
  have hu := valroot v hh ha
  have hp := valroot v hh hz
  have hq : 0<v (w-1) := pos_iff_ne_zero.mpr (by simpa using sub_ne_zero.mpr hn)
  have h₀ : w^2∈roots h := by rw [sq];exact mul_mem_roots hh ha ha
  have h₁ : z^2∈roots h := by rw [sq];exact mul_mem_roots hh hz hz
  apply triple hh ha h₀ hz h₁ hq hl rfl _ _ rfl he
  · rw [v.map_sub_swap,show z^2-z=z*(z-1) by ring,map_mul,hp,one_mul]
  · rw [show w^2-1= -(w^2*(w-1)) by linear_combination hw.pow_eq_one,
      v.map_neg,map_mul,map_pow,hu,one_pow,one_mul]
  rw [v.map_sub_swap,show w^2-w=w*(w-1) by ring,map_mul,hu,one_mul]

end Residue
end HalfFan

end Directions.BandGap.Lift
