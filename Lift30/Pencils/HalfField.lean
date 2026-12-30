/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfCluster
public import Directions.Margin.Mantle27TorusConjugate
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Three prescribed mixed chords determine a cyclotomic ratio
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open IntermediateField

variable {x y z u w t p q r : ℂ}

theorem determine {K : IntermediateField ℚ ℂ}
    (hx : x∈K) (hy : y∈K) (hz : z∈K) (hu : u∈K) (hw : w∈K) (ht : t∈K)
    (h₁ : x≠z) (h₂ : y≠z) (h₃ : u≠w) (h₄ : u≠t)
    (he : p+q*x*u=x+r*u) (hf : p+q*y*w=y+r*w) (hg : p+q*z*t=z+r*t) : r∈K := by
  by_cases hs : x*u=z*t
  · have hr : r=(z-x)/(u-t) := by
      rw [eq_div_iff (sub_ne_zero.mpr h₄)]
      linear_combination q*hs - he + hg
    rw [hr]
    exact K.div_mem (K.sub_mem hz hx) (K.sub_mem hu ht)
  let U := (x-z)*(y*w-z*t)-(y-z)*(x*u-z*t)
  let V := (u-t)*(y*w-z*t)-(w-t)*(x*u-z*t)
  have h : U+r*V=0 := by
    unfold U V
    linear_combination -(y*w-z*t)*(he-hg)+(x*u-z*t)*(hf-hg)
  have hv : V≠0 := by
    intro h'
    have hU : U=0 := by simpa [h'] using h
    have hW : (x-z)*(w-t)-(y-z)*(u-t)=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
      unfold U at hU
      unfold V at h'
      linear_combination (u-t)*hU - (x-z)*h'
    apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))
      (sub_ne_zero.mpr h₃)
    unfold U at hU
    linear_combination z*hW-hU
  have hr : r= -U/V := by
    rw [eq_div_iff hv];linear_combination h
  have hs' := K.sub_mem (K.mul_mem hy hw) (K.mul_mem hz ht)
  have ht' := K.sub_mem (K.mul_mem hx hu) (K.mul_mem hz ht)
  rw [hr]
  exact K.div_mem (K.neg_mem (K.sub_mem (K.mul_mem (K.sub_mem hx hz) hs')
    (K.mul_mem (K.sub_mem hy hz) ht'))) (K.sub_mem (K.mul_mem (K.sub_mem hu ht) hs')
      (K.mul_mem (K.sub_mem hw ht) ht'))

theorem finite_place (h : ¬IsIntegral ℤ z) :
    ∃ V : ValuationSubring ℂ, 1<V.valuation z := by
  let R := (integralClosure ℤ ℂ).toSubring
  have hz : z∉R := h
  obtain ⟨V,_,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hz
  exact ⟨V,lt_of_not_ge (fun h => hv ((V.valuation_le_one_iff _).mp h))⟩

variable {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {h : ℕ}

theorem of_integral (hh : 0<h) (hi : Set.InjOn X ↑T) (hj : Set.InjOn Y ↑T)
    (hx : ∀ i∈T, X i∈roots h) (hy : ∀ i∈T, Y i∈roots h)
    (he : ∀ i∈T, p+q*X i*Y i=X i+r*Y i)
    (hr : ‖r‖=1) (ha : IsIntegral ℤ r) (hn : ∀ n : ℕ, 0<n → r^n≠1) : T.card≤2 := by
  by_contra! ht
  obtain ⟨i,hi',j,hj',k,hk',hij,hik,hjk⟩ := two_lt_card.mp ht
  let : NeZero h := ⟨hh.ne'⟩
  let K := ℚ⟮Apex.edge h⟯
  have hm (x) (hx : x∈roots h) : x∈K := by
    obtain ⟨n,_,rfl⟩ := (Apex.edge_root hh).eq_pow_of_pow_eq_one ((mem_roots hh).mp hx)
    exact K.pow_mem (mem_adjoin_simple_self ..) n
  have ha' := determine (hm _ (hx i hi')) (hm _ (hx j hj')) (hm _ (hx k hk'))
    (hm _ (hy i hi')) (hm _ (hy j hj')) (hm _ (hy k hk'))
    (fun e => hik (hi hi' hk' e)) (fun e => hjk (hi hj' hk' e))
    (fun e => hij (hj hi' hj' e)) (fun e => hik (hj hi' hk' e))
    (he i hi') (he j hj') (he k hk')
  obtain ⟨n,h₀,h₁⟩ := Biquad.Dyadic.unit_cyclotomic hh (Apex.edge_root hh).pow_eq_one ha' ha hr
  exact hn n h₀ h₁

end Residue
end HalfFan

end Directions.BandGap.Lift

