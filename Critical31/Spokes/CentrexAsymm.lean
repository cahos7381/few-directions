/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexFullAsymm
public import Critical31.Spokes.CentrexMixedAsymm

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes)

theorem repeated_asymm_local (hs : 3 ≤ C.s) (ht : 1 < C.T)
    (hd : ∀ i : ℤ, 1 < C.d i) :
    C.s = 3 ∧ ∀ i : ℤ, C.d i = 2 := by
  obtain ⟨q,hq⟩ := C.common_powers hd
  have hg := C.layers hs hd hq
  have he (i : ℤ) : C.d i = 2 := ((hg i).asymm_double ht).2.2
  have hm (i : ℤ) : C.M i = q := by
    have e : (C.A i).card = 2 := he i
    have ht' : C.M i = q^((C.A i).card-1) := (hq i).top _
    rwa [e,show (2:ℕ)-1=1 by decide,pow_one] at ht'
  have hv (i : ℤ) : C.p (i+2) = -C.p i + C.p (i+1) := by
    let Q := C.triple hs i
    obtain ⟨hr,ha,_⟩ := (hg i).asymm_double ht
    have e : C.p (i+2) = (-(C.triple hs i).r) • C.p i +
        (C.triple hs i).a • (C.M (i+1) • C.p (i+1)) := Q.eq
    rwa [hr,ha,hm,neg_smul,one_smul,smul_smul,
      inv_mul_cancel₀ (zero_lt_one.trans (hq 0).grow).ne',one_smul] at e
  refine ⟨?_,he⟩
  by_contra! hn
  have hz : C.p (1+2) = -C.p 0 := by
    rw [hv,show (1:ℤ)+1=0+2 by omega,hv,zero_add]
    abel
  have hv' := C.order 0 (1+2) (by omega) (by omega)
  rw [hz,det_neg_right,det_self,neg_zero] at hv'
  exact lt_irrefl _ hv'

theorem repeated_asymm_bound (hs : 3 ≤ C.s) (ht : 1 < C.T)
    (hd : ∃ i : ℤ, 1 < C.d i) : C.weight ≤ 6 := by
  by_cases hu : ∃ i : ℤ, C.d i = 1
  · exact C.mixed_asymm_bound hs ht hd hu
  push Not at hu
  obtain ⟨he,h⟩ := C.repeated_asymm_local hs ht (fun i => by have := hu i;have := C.d_pos i;omega)
  exact C.three_weight he 0 (h _).le (h _).le (h _).le

theorem repeated_symmetric (hs : 3 ≤ C.s) (hw : 6 < C.weight)
    (hd : ∃ i : ℤ, 1 < C.d i) : C.T = 1 := by
  exact C.scale.eq_or_lt.resolve_right (fun ht =>
    hw.not_ge (C.repeated_asymm_bound hs ht hd)) |>.symm

end IndexedSpokes

end Directions.Critical
