/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQInitial

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

open MeasureGrowth.Alphabet Complex
variable {L : Type*} [Field L] {α x' y' : L} {K k m a : ℕ}

variable [Algebra ℚ L] {σ : Fin m → (L →ₐ[ℚ] ℂ)} {R : ℝ}

theorem Rich.zero (σ : Fin m → (L →ₐ[ℚ] ℂ)) (α : L) (R : ℝ) (K a : ℕ) :
    Rich σ α R K a 0 := by
  intro z hz
  refine ⟨{(0,0)},?_,by simp,?_,?_⟩
  · exact singleton_subset_iff.mpr (mem_product.mpr
      ⟨mem_singleton_self _,mem_singleton_self _⟩)
  · exact fun p hp q hq he =>
      (he ((mem_singleton.mp hp).trans (mem_singleton.mp hq).symm)).elim
  intro p hp i
  rw [mem_singleton.mp hp]
  simpa [place] using hz i

theorem Rich.add (hu : ∀ i, step σ α i≠0)
    (h : Rich σ α R K a n) (g : Rich σ α R K a k) : Rich σ α R K a (k+n) := by
  intro z hz
  let T := step σ α
  let w := fun i => z i / T i^k
  have hw (i : Fin m) : ‖w i‖ ≤ ‖T i‖^n * R := by
    rw [show w i=z i/T i^k from rfl,norm_div,norm_pow,
      div_le_iff₀ (pow_pos (norm_pos_iff.mpr (hu i)) _)]
    have ht := hz i
    rw [pow_add] at ht
    exact ht.trans_eq (by unfold T;ring)
  obtain ⟨S,hS,hc,hs,h'⟩ := h w hw
  let y := fun (p : S) (i : Fin m) => z i-T i^k*place σ p.val.1 p.val.2 i
  have hy (p : S) (i : Fin m) : ‖y p i‖ ≤ ‖T i‖^k * R := by
    have he : y p i=T i^k*(w i-place σ p.val.1 p.val.2 i) := by
      unfold y w
      rw [mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ (hu i))]
    rw [he,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (h' p p.property i) (by positivity)
  choose V hV hd hv hh using fun p => g (y p) (hy p)
  obtain ⟨U,hU,he,hp,hq⟩ := sepFamily.join hS hs hc hV hv hd
  refine ⟨U,hU,he,hp,?_⟩
  intro u hmem i
  obtain ⟨p,b,hb,rfl⟩ := hq u hmem
  change ‖z i-place σ (b.1+α^k*p.val.1) (b.2+α^k*p.val.2) i‖ ≤ R
  rw [place_add,add_comm,←sub_sub]
  exact hh p b hb i

theorem Rich.mul (hu : ∀ i, step σ α i≠0) (h : Rich σ α R K a m) (n : ℕ) :
    Rich σ α R K a (n*m) := by
  induction n with
  | zero => rw [Nat.zero_mul];exact Rich.zero σ α R K a
  | succ n ih => rw [Nat.succ_mul];exact h.add hu ih

end Height

end ComplexGap


end Directions.Critical
