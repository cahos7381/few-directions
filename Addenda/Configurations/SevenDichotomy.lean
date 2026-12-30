module

public import Addenda.Configurations.SevenSize

/-!
# A dichotomy between orders 30 and 42
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple
namespace Seven

open Atoms Frequency

variable {φ : Mark → ℂ} {K : ℕ} {i j : Mark} {S T : Finset Mark}

def linked (S : Finset Mark) (φ : Mark → ℂ) (K : ℕ) : Prop :=
  ∀ T ⊆ S, ∑ i ∈ T, φ i ≠ 0 →
    ∃ i ∈ T, ∃ j ∈ S \ T, (φ j)^K = (φ i)^K

theorem Row.join (q : Row S φ) (he : mean S φ ≠ 0) (hi : i ∈ S) (hj : j ∈ S) :
    (φ i)^42 = (φ j)^42 := by
  have ht := (q.all_six he hi).trans (q.all_six he hj).symm
  rw [←pow_mul,←pow_mul] at ht
  have hz := unit_ne (roots_unit (by decide) (q.sub j hj))
  have h₁ : (φ i/φ j)^210 = 1 := by
    rw [div_pow,(mem_roots (by decide)).mp (q.sub i hi),(mem_roots (by decide)).mp (q.sub j hj),div_one]
  have h₂ : (φ i/φ j)^(91*6) = 1 := by rw [div_pow,ht,div_self (pow_ne_zero _ hz)]
  have h₃ : (φ i/φ j)^42 = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (show orderOf (φ i/φ j) ∣ Nat.gcd 210 (91*6) from Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂))
  rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hz)] at h₃

theorem Row.vanish (q : Row S φ) (he : mean S φ = 0) (hw : w ∈ roots 7) :
    ∑ i ∈ part S φ w, φ i = 0 := by
  have ht := (q.constant hw).trans he
  have hf (i) (hi : i ∈ part S φ w) : φ i ^ 91 = φ i*w^3 := by
    rw [←(mem_filter.mp hi).2,←pow_mul,←pow_succ']
  rw [sum_congr rfl hf,←sum_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ (unit_ne (roots_unit (by decide) hw)))

theorem Row.link (q : Row S φ) (he : mean S φ = 0) : linked S φ 30 := by
  intro T hs hn
  by_contra! bad
  apply hn
  rw [←sum_fiberwise_of_maps_to (t := roots 7) (g := fun i => (φ i)^30)
    (fun i hi => q.maps (hs hi))]
  apply sum_eq_zero
  intro w hw
  by_cases ht : (T.filter fun i => (φ i)^30 = w).Nonempty
  · obtain ⟨i,hi⟩ := ht
    obtain ⟨hi,hfi⟩ := mem_filter.mp hi
    have hh : T.filter (fun i => (φ i)^30 = w) = part S φ w := by
      refine Subset.antisymm (filter_subset_filter _ hs) ?_
      intro j hj
      obtain ⟨hj,hfj⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨?_,hfj⟩
      by_contra h
      exact bad i hi j (mem_sdiff.mpr ⟨hj,h⟩) (hfj.trans hfi.symm)
    rw [hh,q.vanish he hw]
  rw [not_nonempty_iff_eq_empty.mp ht,sum_empty]

theorem shrink (q : Row S φ) : linked S φ 30 ∨ linked S φ 42 := by
  by_cases e : mean S φ = 0
  · exact Or.inl (q.link e)
  right
  intro T hs hn
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp (show T ≠ ∅ by intro he;rw [he,sum_empty] at hn;exact hn rfl)
  obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp (show S \ T ≠ ∅ by
    intro ht
    exact hn (by rw [Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp ht),q.zero]))
  exact ⟨i,hi,j,hj,q.join e (mem_sdiff.mp hj).1 (hs hi)⟩

end Seven
end Triple

end Trace

end Directions
