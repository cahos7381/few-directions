module

public import Addenda.Asymptotics.Steps28Ratios

/-!
# Subpower counting for real quotients with long power certificates

The space of initial numerators and denominators is fixed first. The space
of coefficients in the higher power tests can then be arbitrarily large.
In the induction it is the dimension of the cross products of numerators
and denominators that controls the exponent.
-/

@[expose] public section
noncomputable section

open Finset Module

namespace Directions.BandGap.Escape28.Clock.Steps

variable {ι α : Type} [Fintype ι] [Fintype α]
    {k d p : ℕ} {S : Subalgebra ℚ ℝ} {w : ι → ℝ}

theorem count_rank (hs : Separates S k) (hd : 0 < d) (hp : p*k ≤ d)
    (w : ι → ℝ) (U : Submodule ℚ S) [FiniteDimensional ℚ U]
    (V : Submodule ℚ (ι → ℚ)) (r : ℕ) (hr : finrank ℚ U + finrank ℚ V ≤ r) :
    Count k d p w U V := by
  classical
  induction r using Nat.strong_induction_on generalizing U V with
  | ind r ih =>
    by_cases hU : U = ⊥
    · subst U
      exact count_bot ..
    obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    by_cases hm : ∃ m : ι → ℤ, coeff m ∈ V ∧ word w m ≠ 0
    · obtain ⟨m,hv,hwm⟩ := hm
      obtain ⟨E,hE,hA,hf,hk,f,z,hu',hm',hfz⟩ := specialize hs w m hwm u hne
      have h₁ : U ⊓ LinearMap.ker f.toLinearMap < U := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro he
        exact hu' (show u ∈ LinearMap.ker f.toLinearMap from
          (show u ∈ U ⊓ LinearMap.ker f.toLinearMap from he.symm ▸ hu).2)
      have h₂ : V ⊓ LinearMap.ker (ratWord z) < V := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro he
        apply hm'
        rw [← ratWord_coeff]
        exact (show coeff m ∈ V ⊓ LinearMap.ker (ratWord z) from he.symm ▸ hv).2
      have ht := Submodule.finrank_lt_finrank_of_lt h₁
      have hv' := Submodule.finrank_lt_finrank_of_lt h₂
      refine Count.lift hd hp hk (f := f) (z := z) hfz h₁ ?_ ?_
      · exact ih _ (lt_of_lt_of_le (Nat.add_lt_add_right ht _) hr) _ _ le_rfl
      exact ih _ (lt_of_lt_of_le (Nat.add_lt_add_left hv' _) hr) _ _ le_rfl
    refine ⟨0,fun N _ T a b m _ _ hv hh => ?_⟩
    have ht : T = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hm ⟨m x,hv x hx,(hh x hx).1⟩
    simp [ht]

def Ratio (v : α → ℝ) (x : ℝ) : Prop :=
  ∃ a b : α → ℤ, word v a = x * word v b ∧ word v b ≠ 0

def Admitted (v : α → ℝ) (k d : ℕ) (w : ι → ℝ) (R : ℕ) (x : ℝ) : Prop :=
  Ratio v x ∧ ∃ m : ι → ℤ, Tested k d w R x m

theorem subpower (v : α → ℝ) :
    ∃ k a : ℕ, 0 < k ∧ ∀ p d : ℕ, 0 < d → p*k ≤ d →
      ∀ (ι : Type) [Fintype ι] (w : ι → ℝ),
        ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ T : Finset ℝ,
          (∀ x ∈ T, Admitted v k d w (N^p) x) → T.card ≤ C * N^a := by
  classical
  let S := Algebra.adjoin ℚ (Set.range v)
  have : Algebra.FiniteType ℚ S := Algebra.FiniteType.adjoin_of_finite (Set.finite_range v)
  obtain ⟨k,hk,hs⟩ := separates S
  let s : α → S := fun i => ⟨v i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let U := Submodule.span ℚ (Set.range s)
  have hu : U.FG := Submodule.fg_span (Set.finite_range s)
  have : FiniteDimensional ℚ (U*U : Submodule ℚ S) := Module.Finite.of_fg (hu.mul hu)
  have hmem (n : α → ℤ) : word s n ∈ U := by
    apply U.sum_mem
    intro i _
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  have hval (n : α → ℤ) : ((word s n : S) : ℝ) = word v n := by
    change S.val (word s n) = _
    simp only [word,map_sum,map_zsmul]
    rfl
  refine ⟨k,2*(k+1)*finrank ℚ (U*U : Submodule ℚ S),hk,fun p d hd hp ι _ w => ?_⟩
  obtain ⟨C,hC⟩ := count_rank hs hd hp w (U*U) ⊤ _ le_rfl
  refine ⟨C,fun N hn T ht => ?_⟩
  have hh (x) (hx : x ∈ T) := (ht x hx).1
  unfold Ratio at hh
  choose! a b ha hb using hh
  choose! m hm using fun x hx => (ht x hx).2
  apply hC N hn T (fun x => word s (a x)) (fun x => word s (b x)) m
  · intro x hx
    rw [hval,hval]
    exact ⟨ha _ hx,hb _ hx⟩
  · intro x _ y _
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul (hmem _) (hmem _))
      (Submodule.mul_mem_mul (hmem _) (hmem _))
  · exact fun _ _ => Submodule.mem_top
  exact hm

end Directions.BandGap.Escape28.Clock.Steps
