module

public import Directions.Margin.MannFilter

/-!
# Recovering the exceptional exponent using a missing root
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mann

open scoped Classical Pointwise
variable {ι α β : Type*} {S T : Finset ι} {x y z a b c u v : ℂ}
  {f g : ι → ℂ} {h n m p q k r s t j L K : ℕ}

theorem good_band (a : ι → ℚ) (hp : p.Prime) (hk : 0<k)
    (hf : ∀ i ∈ S, f i ∈ roots (p*k)) (hz : ∑ i ∈ S, (a i:ℂ)*f i = 0)
    (hj : ¬p ∣ j*k+1) : band S f a k j = 0 :=
  rotate a (Nat.mul_pos hp.pos hk) (basic hp hj) hf hz

theorem zero_band (a : ι → ℚ) (hp : p.Prime) (hk : 0<k)
    (hl : p ∣ k ∨ S.card < p)
    (hf : ∀ i ∈ S, f i ∈ roots (p*k)) (hz : ∑ i ∈ S, (a i:ℂ)*f i = 0)
    (hj : j < p) : band S f a k j = 0 := by
  by_cases he : p ∣ j*k+1
  · have hs := hl.resolve_left (fun h => good hp h j he)
    have hc : (S.image (fun i => (f i)^k)).card < (roots p).card :=
      card_image_le.trans_lt (hs.trans_eq (card_roots hp.pos).symm)
    obtain ⟨x,hx,hno⟩ := exists_mem_notMem_of_card_lt_card hc
    have ht : S.filter (fun i => f i^k=x) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => hno ?_
      exact mem_image.mpr ⟨i,mem_filter.mp hi⟩
    have h := filter_band a hp.pos hk hf hx
    rw [ht,sum_empty,mul_zero,sum_eq_single_of_mem j (mem_range.mpr hj)] at h
    · exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _
        (inv_ne_zero (unit_ne (roots_unit hp.pos hx))))
    intro s hs hne
    rw [good_band a hp hk hf hz (fun e => hne (single hp hj (mem_range.mp hs) e he)),
      mul_zero]
  exact good_band a hp hk hf hz he

theorem slice (a : ι → ℚ) (hp : p.Prime) (hk : 0<k)
    (hl : p ∣ k ∨ S.card < p)
    (hf : ∀ i ∈ S, f i ∈ roots (p*k)) (hz : ∑ i ∈ S, (a i:ℂ)*f i = 0)
    (hx : x ∈ roots p) : ∑ i ∈ S with f i^k=x, (a i:ℂ)*f i = 0 := by
  have h := filter_band a hp.pos hk hf hx
  have he := sum_eq_zero (s:=range p) (f:=fun j => (x⁻¹)^j*band S f a k j) (fun j hj =>
    mul_eq_zero_of_right _ (zero_band a hp hk hl hf hz (mem_range.mp hj)))
  exact (mul_eq_zero.mp (h.symm.trans he)).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

end Mann

end Directions
