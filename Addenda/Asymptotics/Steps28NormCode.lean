module

public import Addenda.Asymptotics.Steps28Norm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Counting a specialized ratio from shifted field norms

In degree at most k, k+1 norm values determine the polynomial whose roots
are the conjugates. The high powers in the interpolation identities cost
only one bounded word per shift.
-/

@[expose] public section
noncomputable section

open Finset Module Polynomial

namespace Directions.BandGap.Escape28.Clock.Steps

variable {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    {k : ℕ}

def normCode (k : ℕ) (x : E) (j : Fin (k+1)) : ℚ := Algebra.norm ℚ ((j.val:E) - x)

theorem code_conjugate (hk : finrank ℚ E ≤ k) (ι : E →ₐ[ℚ] AlgebraicClosure ℚ)
    {x y : E} (h : normCode k y = normCode k x) :
    ∃ σ : E →ₐ[ℚ] AlgebraicClosure ℚ, ι y = σ x := by
  classical
  let L := AlgebraicClosure ℚ
  let P : E → L[X] := fun z => ∏ σ : E →ₐ[ℚ] L, (X - C (σ z))
  have hd (z : E) : (P z).natDegree ≤ k := by
    apply (natDegree_prod_le _ _).trans
    simpa only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_univ,AlgHom.card] using hk
  have he (z : E) (j : Fin (k+1)) :
      (P z).eval (j.val:L) = algebraMap ℚ L (normCode k z j) := by
    simp only [P,eval_prod,eval_sub,eval_X,eval_C,normCode,
      Algebra.norm_eq_prod_embeddings ℚ L,map_sub,map_natCast]
  have hh : P y = P x := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun j : Fin (k+1) => (j.val:L))
    · exact fun i j heq => Fin.ext (Nat.cast_injective heq)
    · intro i
      rw [he,he,h]
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le (hd _) (hd _))
  have hz : (P x).eval (ι y) = 0 := by
    rw [← hh]
    simp only [P,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff]
    exact ⟨ι,mem_univ _,sub_self _⟩
  simp only [P,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,sub_eq_zero] at hz
  obtain ⟨σ,_,hs⟩ := hz
  exact ⟨σ,hs⟩

theorem normCode_fiber (hk : finrank ℚ E ≤ k) (T : Finset E) (c : Fin (k+1) → ℚ) :
    (T.filter fun y => normCode k y = c).card ≤ k := by
  classical
  let S := T.filter fun y => normCode k y = c
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · change S.card ≤ _
    simp [he]
  let ι : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let U := (univ : Finset (E →ₐ[ℚ] AlgebraicClosure ℚ)).image (fun σ => σ x)
  have hf : S.image ι ⊆ U := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨σ,hσ⟩ := code_conjugate hk ι
      ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)
    exact mem_image.mpr ⟨σ,mem_univ _,hσ.symm⟩
  change S.card ≤ k
  rw [← card_image_of_injective S ι.injective]
  apply (card_le_card hf).trans
  exact card_image_le.trans (by rwa [card_univ,AlgHom.card])

theorem normCode_count (hk : finrank ℚ E ≤ k) {R : ℕ} (T : Finset E)
    (h : ∀ x ∈ T, ∀ j, size (normCode k x j) ≤ R) :
    T.card ≤ k * (3 * R^2)^(k+1) := by
  classical
  let U := fun j => T.image fun x => normCode k x j
  have hu (j) : (U j).card ≤ 3 * R^2 := by
    apply few_small
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h x hx j
  have hm (x) (hx : x ∈ T) : normCode k x ∈ Fintype.piFinset U :=
    Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx
  refine (card_le_mul_card_image_of_maps_to hm k (fun c _ => normCode_fiber hk T c)).trans ?_
  rw [Fintype.card_piFinset]
  apply Nat.mul_le_mul_left
  exact (prod_le_prod (s := univ) (g := fun _ => 3 * R^2) (fun j _ => hu j)).trans
    (by simp)

variable {ι : Type} [Fintype ι] {d p : ℕ}

def Powered (k d : ℕ) (w : ι → E) (R : ℕ) (x : E) : Prop :=
  ∃ u : E, u ≠ 0 ∧ InBox w R u ∧
    ∀ j : Fin (k+1), InBox w R (u * ((j.val : E) - x)^d)

theorem powered_count (hk : finrank ℚ E ≤ k) (hd : 0 < d) (hp : p*k ≤ d)
    (w : ι → E) : ∃ L : ℕ, ∀ N : ℕ, 0 < N → ∀ T : Finset E,
      (∀ x ∈ T, Powered k d w (N^p) x) → T.card ≤ L * N^(2*(k+1)) := by
  obtain ⟨M,_,hm⟩ := norm_size w
  refine ⟨k * (3 * M^2)^(k+1),fun N hn T hT => ?_⟩
  have hh (x) (hx : x ∈ T) (j) : size (normCode k x j) ≤ M*N := by
    obtain ⟨u,hu,hw,hs⟩ := hT x hx
    have hb := hm _ _ _ hw (hs j) hu
    rw [map_mul,map_pow,mul_div_cancel_left₀ _ (Algebra.norm_ne_zero_iff.mpr hu),
      size_power,← pow_mul] at hb
    apply (Nat.pow_le_pow_iff_left hd.ne').mp
    rw [mul_pow]
    exact hb.trans (Nat.mul_le_mul (Nat.le_self_pow hd.ne' _)
      (Nat.pow_le_pow_right hn ((Nat.mul_le_mul_left p hk).trans hp)))
  apply (normCode_count hk T hh).trans
  rw [mul_pow M,← mul_assoc 3,mul_pow,← mul_assoc,pow_mul]

end Directions.BandGap.Escape28.Clock.Steps
