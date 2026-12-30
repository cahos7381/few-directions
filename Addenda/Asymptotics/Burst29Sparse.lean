module

public import Addenda.Asymptotics.Burst29Tiles

/-!
# A common sparse family with no lower bound on a single gap

The loss in the number of colors is fixed before the window sizes.
All larger ranks may have arbitrarily small individual gaps.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {B D H A L R T k q n M K i j : ℕ}

theorem sparse (A : ℕ) (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) {C : ℕ} (hC : 0 < C) :
    ∃ T : ℕ → ℕ, (∀ k, 0 < T k) ∧ ∀ n : ℕ, ∃ M N : ℕ, A*(n+1) < M ∧
      ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (μ : ℝ),
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e ∧
        Density (slopeSet P) A μ (angle e) ∧ Calm (slopeSet P) C M μ (angle e)) →
      ∃ A ⊆ E, 4*q*E.card ≤ 4*q*A.card+P.card^2 ∧ ∀ e ∈ A, SparseBoxes P B T μ n e := by
  choose L N hL h using fun k : ℕ =>
    marked_sparse hd hb (show 0 < 4*q*2^(k+1) by positivity) hC A k
  let T (k : ℕ) := C*L k
  refine ⟨T,fun k => Nat.mul_pos hC (hL k),fun n => ?_⟩
  let R := range (n+1)
  let M := A*(n+1)+1+R.sup L
  refine ⟨M,R.sup N,by unfold M; omega,fun P hp hP hn hm hc μ E he => ?_⟩
  let F (k : ℕ) := E.filter fun e => T k < k*(box P B (T k) μ e).card
  have hf (k) (hk' : k < n+1) : 4*q*2^(k+1)*(F k).card ≤ P.card^2 := by
    have hi : k ∈ R := mem_range.mpr hk'
    apply (h k P hp hP ((le_sup (f := N) hi).trans hn) hm hc μ (F k) _).le
    intro e he'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he'
    obtain ⟨hl,hd',hg⟩ := he e h₁
    have h₃ := le_sup (f := L) hi
    refine ⟨hl,⟨hd' 1,hd' _⟩,?_,h₂⟩
    simpa only [Within,Nat.cast_mul] using hg (L k) (show L k ≤ M by unfold M; omega)
  let U := R.biUnion F
  have hu : 4*q*U.card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left (c := 2^(n+1)) _ (by positivity)
    have hh := union_budget hf
    change 4*q*2^(n+1)*U.card+P.card^2 ≤ _ at hh
    linarith only [hh,Nat.zero_le (P.card^2)]
  refine ⟨E \ U,sdiff_subset,?_,?_⟩
  · have he' : U ⊆ E := biUnion_subset.mpr fun _ _ => filter_subset ..
    have h' := card_sdiff_add_card_eq_card he'
    linarith only [hu,congrArg (4*q * ·) h']
  intro e ha k hk'
  obtain ⟨hx,hy⟩ := mem_sdiff.mp ha
  exact le_of_not_gt fun hlt =>
    hy (mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,hlt⟩⟩)

end Directions.BandGap.Escape28.Clock.Burst
