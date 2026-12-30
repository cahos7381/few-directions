module

public import Lift30.Background.Rigidity.Escape28Tiles

/-!
# Sparse crowded observations at any prescribed sequence of accuracies

The cost constant is independent of the block length, so the block lemma
can be applied before any heights or widths are chosen.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {μ : ℝ}
    {B D L T k q n M K : ℕ}

theorem ready_sparse (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) {C : ℕ} (hC : 0 < C) (k : ℕ) :
    ∃ L N, 0 < L ∧ ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (μ : ℝ) (E : Finset (ℂ × ℂ)), (∀ f ∈ E, Ready P B L (C*L) k μ f) →
        q*E.card < P.card^2 := by
  obtain ⟨L,N,hL,h⟩ := one_sparse hd hq (cost B*k)
  refine ⟨L,N,hL,fun P hp hP hn hm hc μ E he => ?_⟩
  apply h P hp hn hm hc E (fun f hf => (he f hf).long.mem)
  intro b
  apply tile_cover (L := L) (T := C*L) (μ := μ) hp hb hP
    (by rw [Nat.add_mul,one_mul]) (by positivity)
  intro e he'
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he'
  exact ⟨he _ h₁,(mem_filter.mp h₂).2⟩

theorem union_budget {α : Type} [DecidableEq α] {F : ℕ → Finset α} {m q a : ℕ}
    (h : ∀ i < m, 4*q*2^(i+1)*(F i).card ≤ a) :
    4*q*2^m*((range m).biUnion F).card+a ≤ 2^m*a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h₂ := h m (Nat.lt_succ_self m)
    rw [range_add_one,biUnion_insert]
    apply le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (card_union_le (F m) ((range m).biUnion F))) _)
    rw [pow_succ] at h₂ ⊢
    linarith only [h₁,h₂]

def SparseBoxes (P : Finset ℂ) (B : ℕ) (T : ℕ → ℕ) (μ : ℝ)
    (n : ℕ) (e : ℂ × ℂ) : Prop :=
  ∀ k ≤ n, k*(box P B (T k) μ e).card ≤ T k

theorem sparse_common (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) {C : ℕ} (hC : 0 < C) :
    ∃ T : ℕ → ℕ, (∀ k, 0 < T k) ∧ ∀ n : ℕ, ∃ M N : ℕ, 2*n < M ∧
      ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (μ : ℝ),
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e ∧
        ∀ L ≤ M, 2*radius B (C*L) < M → Window (slopeSet P) L (C*L) (radius B (C*L)) μ (angle e)) →
      ∃ A ⊆ E, 4*q*E.card ≤ 4*q*A.card+P.card^2 ∧ ∀ e ∈ A, SparseBoxes P B T μ n e := by
  choose L N hL h using fun k : ℕ =>
    ready_sparse hd hb (show 0 < 4*q*2^(k+1) by positivity) hC k
  let T (k : ℕ) := C*L k
  refine ⟨T,fun k => Nat.mul_pos hC (hL k),fun n => ?_⟩
  let R := range (n+1)
  let M := 2*n+1+R.sup L+2*R.sup (fun k => radius B (T k))
  refine ⟨M,R.sup N,by unfold M; omega,fun P hp hP hn hm hc μ E he => ?_⟩
  let F (k : ℕ) := E.filter fun e => T k < k*(box P B (T k) μ e).card
  have hf (k) (hk' : k < n+1) : 4*q*2^(k+1)*(F k).card ≤ P.card^2 := by
    have hi : k ∈ R := mem_range.mpr hk'
    apply (h k P hp hP ((le_sup (f := N) hi).trans hn) hm hc μ (F k) _).le
    intro e he'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he'
    obtain ⟨hl,hg⟩ := he e h₁
    have h₃ := le_sup (f := L) hi
    have h₄ : radius B (T k) ≤ R.sup (fun k => radius B (T k)) := le_sup (f := fun k => radius B (T k)) hi
    refine ⟨hl,hg (L k) (by unfold M; omega) ?_,h₂⟩
    change 2*radius B (T k) < M
    unfold M
    omega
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

theorem sparse_windows (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ T : ℕ → ℕ, (∀ k, 0 < T k) ∧ ∀ n : ℕ, ∃ M N : ℕ, 2*n < M ∧
      ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (μ : ℝ), 0 < μ → ∀ K : ℕ, 2 ≤ K →
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e ∧ Guarded (slopeSet P) B K M μ (angle e)) →
      ∃ A ⊆ E, 4*q*E.card ≤ 4*q*A.card+P.card^2 ∧ ∀ e ∈ A, SparseBoxes P B T μ n e := by
  obtain ⟨T,hT,h⟩ := sparse_common hd hb hq (Nat.succ_pos B)
  refine ⟨T,hT,fun n => ?_⟩
  obtain ⟨M,N,hr,hu⟩ := h n
  refine ⟨M,N,hr,fun P hp hP hn hm hc μ hμ K hk E he =>
    hu P hp hP hn hm hc μ E (fun e hx => ⟨(he e hx).1,?_⟩)⟩
  exact fun L hL hR => (he e hx).2.window hk hμ hL le_rfl hR

end Directions.BandGap.Escape28.Clock
