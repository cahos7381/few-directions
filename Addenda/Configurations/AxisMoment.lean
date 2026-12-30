module

public import Addenda.Configurations.OrderMoments

/-!
# A finite frequency separation lemma for arbitrary rational weights
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

variable {p r : ℂ}

namespace Frequency

variable {ι : Type*} {S T : Finset ι} {val : ι → ℂ} {weight : ι → ℚ} {e K : ℕ}

def covers (K n : ℕ) := ∀ r : ℕ, r.Prime → r ≤ n → r ∣ K

theorem twist (hh : 0 < h) (he : e.Coprime h) (ha : ∀ i ∈ S, val i ∈ roots h)
    (hs : ∑ i ∈ S, (weight i:ℂ)*val i = 0) :
    ∑ i ∈ S, (weight i:ℂ)*(val i)^e = 0 := by
  obtain ⟨f,hf,hpow⟩ := Torsion.transport hh he (one_ne_zero : (1:ℂ) ≠ 0)
  have h (i) (hi : i ∈ S) : f ((weight i:ℂ)*val i) = (weight i:ℂ)*(val i)^e := by
    have hu : f (weight i) = (weight i:ℂ) := by
      simpa [Algebra.smul_def,hf] using map_rat_smul f (weight i) (1:ℂ)
    rw [mul_comm,hpow _ (ha _ hi),hu,mul_comm]
  rw [←sum_congr rfl h,←map_sum,hs,map_zero]

/-- A nonvanishing partial sum has a term linked to the complementary
sum by a quotient of bounded order. Coincident indices are retained. -/
theorem link [DecidableEq ι] (hh : 0 < h) (hk : covers K S.card) (ha : ∀ i ∈ S, val i ∈ roots h)
    (hs : ∑ i ∈ S, (weight i:ℂ)*val i = 0)
    (ht : T ⊆ S) (hn : ∑ i ∈ T, (weight i:ℂ)*val i ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ S \ T, (val j / val i)^K = 1 := by
  classical
  obtain ⟨e,he,hm⟩ := Conductor.step hh hk
  let f := fun i => (val i)^(K*e)
  let g := fun i => (weight i:ℂ)*val i
  have hv (t) (ht : t < S.card) : ∑ i ∈ S, g i * (f i)^t = 0 := by
    rw [←twist hh (hm t ht) ha hs]
    apply sum_congr rfl
    intro i _
    dsimp only [f,g]
    rw [pow_succ,pow_mul]
    ring
  by_contra! bad
  apply hn
  rw [←sum_fiberwise_of_maps_to (t := T.image f) (g := f) (fun i hi => mem_image_of_mem f hi)]
  apply sum_eq_zero
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hsub : T.filter (fun j => f j = f i) = S.filter (fun j => f j = f i) := by
    apply Subset.antisymm (filter_subset_filter _ ht)
    intro j hj
    obtain ⟨hj,heq⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨?_,heq⟩
    by_contra hj'
    apply bad i hi j (mem_sdiff.mpr ⟨hj,hj'⟩)
    apply Conductor.lower (n := h) _ he
    · rw [div_pow]
      change f j / f i = 1
      rw [heq,div_self (show f i ≠ 0 from pow_ne_zero _ (unit_ne (roots_unit hh (ha _ (ht hi)))))]
    rw [div_pow,(mem_roots hh).mp (ha _ hj),(mem_roots hh).mp (ha _ (ht hi)),div_one]
  rw [hsub,sum_filter]
  exact Conductor.collect S f g (f i) hv

end Frequency

end Trace

end Directions
