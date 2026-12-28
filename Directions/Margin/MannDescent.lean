module

public import Directions.Margin.MannSlice

/-!
# The primorial filter for arbitrary rational relations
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

theorem rescale (a : ι → ℚ) (hb : b ≠ 0) (x : ℂ)
    (he : ∑ i ∈ S with (f i/b)^K=x/b^K, (a i:ℂ) * (f i/b) = 0) :
    ∑ i ∈ S with f i^K=x, (a i:ℂ)*f i = 0 := by
  simp only [div_pow,div_left_inj₀ (pow_ne_zero K hb),←mul_div_assoc,←sum_div] at he
  exact (div_eq_zero_iff.mp he).resolve_right hb

theorem divisible (a : ι → ℚ) (hh : 0<h) (hd : h ∣ K)
    (hf : ∀ i ∈ S, f i ∈ roots h) (hz : ∑ i ∈ S, (a i:ℂ)*f i = 0)
    (x : ℂ) : ∑ i ∈ S with f i^K=x, (a i:ℂ)*f i = 0 := by
  obtain ⟨k,rfl⟩ := hd
  rw [sum_filter]
  calc
    _ = ∑ i ∈ S, if (1:ℂ)=x then (a i:ℂ)*f i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [pow_mul,(mem_roots hh).mp (hf i hi),one_pow]
    _ = _ := by by_cases he : (1:ℂ)=x <;> simp [he,hz]

/-- Partition a rational relation by equal primorial powers. Each part still sums to zero. -/
theorem fibres (a : ι → ℚ) (hh : 0<h) (hs : S.card ≤ L)
    (hf : ∀ i ∈ S, f i ∈ roots h) (hz : ∑ i ∈ S, (a i:ℂ)*f i = 0)
    (x : ℂ) : ∑ i ∈ S with f i^(primorial L)=x, (a i:ℂ)*f i = 0 := by
  induction h using Nat.strong_induction_on generalizing S f x with
  | ind h ih =>
    by_cases hd : h ∣ primorial L
    · exact divisible a hh hd hf hz x
    obtain ⟨p,k,hp,rfl,hk⟩ := split hd
    have hk' : 0<k := Nat.pos_of_mul_pos_left hh
    have ht : k < p*k := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk'
    have hr (i) (hi : i∈S) : f i^k ∈ roots p := by
      rw [mem_roots hp.pos,←pow_mul,mul_comm k p]
      exact (mem_roots hh).mp (hf i hi)
    rw [←sum_fiberwise_of_maps_to (g:=fun i => f i^k) (t:=roots p)
      (fun i hi => hr i (mem_filter.mp hi).1)]
    refine sum_eq_zero fun z hzr => ?_
    rw [filter_comm]
    let T := S.filter fun i => f i^k=z
    change ∑ i ∈ T with f i^(primorial L)=x, (a i:ℂ)*f i = 0
    rcases eq_empty_or_nonempty T with hT|⟨j,hj⟩
    · simp [hT]
    have hs' : T ⊆ S := filter_subset ..
    have hb := unit_ne (roots_unit hh (hf j (hs' hj)))
    have hz' : ∑ i ∈ T, (a i:ℂ)*f i = 0 :=
      slice a hp hk' (hk.imp_right (hs.trans_lt ·)) hf hz hzr
    apply rescale a hb
    apply ih k ht hk' ((card_le_card hs').trans hs)
    · intro i hi
      rw [mem_roots hk',div_pow,(mem_filter.mp hi).2,(mem_filter.mp hj).2,
        div_self (unit_ne (roots_unit hp.pos hzr))]
    simp only [←mul_div_assoc,←sum_div,hz',zero_div]

end Mann

end Directions
