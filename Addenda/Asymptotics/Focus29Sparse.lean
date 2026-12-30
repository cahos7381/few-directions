module

public import Addenda.Asymptotics.Focus29Speed

/-!
# Simultaneous sparse tests for blocks with different scales

The selected set is large in the original collection. For a given test,
each marked edge uses the unit of its own rank block, defined using the
original collection before the selection.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}

def height (B C : ℕ) := (2*B+1)*rate B C

def levelCost (B C k : ℕ) := 2*height B C*k

def Thin (P : Finset ℂ) (B C : ℕ) (L : ℕ → ℕ) (u : ℕ → ℕ → ℝ)
    (n : ℕ) (e : ℂ × ℂ) : Prop :=
  ∀ k ≤ n, let v := u k (label P e/L k)
    Within P (L k) (rate B C*L k) v (angle e) ∧
    levelCost B C k*(box P B (height B C*L k) v e).card ≤ height B C*L k

theorem sparse (A : ℕ) (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) (hC : 0 < C) :
    ∃ L : ℕ → ℕ, (∀ k, 0 < L k) ∧ ∀ n : ℕ, ∃ M N : ℕ,
      ∀ R ≥ M, ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (s : ℂ × ℂ → ℝ) (E : Finset (ℂ × ℂ)), (∀ e ∈ E, Located P B A C R s e) →
      ∃ F ⊆ E, 4*q*E.card ≤ 4*q*F.card+P.card^2 ∧
        ∃ u, ∀ e ∈ F, Thin P B C L u n e := by
  have hT : 0 < height B C := by unfold height rate; positivity
  choose L N hL h using fun k : ℕ =>
    varying_sparse hd hb (show 0 < 4*q*2^(k+1) by positivity) hT A (levelCost B C k)
  refine ⟨L,hL,fun n => ?_⟩
  let I := range (n+1)
  let r (k : ℕ) := radius B (height B C*L k)
  refine ⟨2*I.sup L+I.sup r,I.sup N,fun R hR P hp hP hn hm hc s E he => ?_⟩
  let u (k : ℕ) := speedAt P E s (L k)
  let V (k : ℕ) (e : ℂ × ℂ) := box P B (height B C*L k) (u k (label P e/L k)) e
  let F (k : ℕ) := E.filter fun e => height B C*L k < levelCost B C k*(V k e).card
  have hr (k) (hk : k < n+1) : 2*L k ≤ R :=
    (Nat.mul_le_mul_left 2 (le_sup (f:=L) (show k ∈ I from mem_range.mpr hk))).trans ((Nat.le_add_right _ _).trans hR)
  have hf (k) (hk' : k < n+1) : 4*q*2^(k+1)*(F k).card ≤ P.card^2 := by
    have hi : k ∈ I := mem_range.mpr hk'
    apply (h k P hp hP ((le_sup (f := N) hi).trans hn) hm hc (u k) (F k) _).le
    intro e he'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he'
    obtain ⟨ha,hb'⟩ := located he hb (hL k) (hr k hk') h₁
    have hh : r k ≤ R := (le_sup (f:=r) hi).trans ((Nat.le_add_left _ _).trans hR)
    refine ⟨(he _ h₁).1,⟨ha 1 (by omega),ha (r k) (by omega)⟩,?_,h₂⟩
    intro t ht hi hj
    apply (hb' t ht hi hj).trans
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega)))
  let U := I.biUnion F
  have hu : 4*q*U.card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left (c := 2^(n+1)) _ (by positivity)
    have hh := union_budget hf
    change 4*q*2^(n+1)*U.card+P.card^2 ≤ _ at hh
    linarith only [hh,Nat.zero_le (P.card^2)]
  refine ⟨E \ U,sdiff_subset,?_,u,?_⟩
  · have he' : U ⊆ E := biUnion_subset.mpr fun _ _ => filter_subset ..
    have h' := card_sdiff_add_card_eq_card he'
    linarith only [hu,congrArg (4*q * ·) h']
  intro e ha k hk'
  obtain ⟨hx,hy⟩ := mem_sdiff.mp ha
  refine ⟨(located he hb (hL k) (hr k (by omega)) hx).2,?_⟩
  exact le_of_not_gt fun hlt =>
    hy (mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,hlt⟩⟩)

end Directions.BandGap.Escape28.Clock.Focus
