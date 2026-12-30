module

public import Addenda.Asymptotics.Burst29Chain

/-!
# Reading short expressions on a separated subfamily of one slope

The subfamily keeps a fraction depending only on the rank density, so
that its growth constant is fixed before compactness is applied.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

open Steps

variable {α : Type} [Fintype α] {g : α → ℝ}
variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {T : ℕ → ℕ} {f : ℕ → ℂ × ℂ}
    {μ d : ℝ} {B H A n K M : ℕ}

theorem patch_of_row (hp : Wiring.Regular P) (hb : 0 < B) (hP : Bounded P B)
    (hm : 0 < μ) (hμ : μ ≤ B*(P.card:ℝ)) (hr : A*(n+1) < M)
    (ht : 1+(2*M+2*n+1)*(n+1) ≤ K) (hd : |d| ≤ B) (hw : Density (slopeSet P) A μ d)
    (hg : Covers (slopeSet P) g K M μ d)
    (he : ∀ e ∈ E, Long P B e) (ha : ∀ e ∈ E, angle e = d)
    (hsep : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      τ B ≤ |e.1.re-f.1.re|+|readout μ d e.1-readout μ d f.1|)
    (hs : ∀ e ∈ E, SparseBoxes P B T μ n e)
    (hn : P.card ≤ H*E.card) (hl : 2*n ≤ E.card) (hE : E.Nonempty) :
    ∃ x y, Patch (growth B H) (τ B) T (fun k => width B (T k)) n g x y := by
  have hc : (0:ℝ) < growth B H := by unfold growth; positivity
  obtain ⟨a,_,f,hi,hf⟩ := select_near (u := fun e : ℂ × ℂ => readout μ d e.1)
    hl hE hc (growth_bound hP hd hm hμ he hn)
  have he' (i) := he (f i) (hf i).1
  have ha' (i) := ha (f i) (hf i).1
  have hs' (i) := hs (f i) (hf i).1
  have hi' : Set.InjOn (fun i => (f i).1) ↑(range n) := by
    have hu := first_injective (E := E) (i := rank (slopeSet P) d) hp
      (fun e he₀ => (he e he₀).mem) (fun e h => congrArg _ (ha e h))
    exact fun i h₁ j h₂ hh => hi h₁ h₂ (hu (hf i).1 (hf j).1 hh)
  let z := readout μ d a.1
  have hh (i j : ℕ) (hne : (f i).1.re ≠ (f j).1.re) :
      ∃ e ∈ slopeSet P, time (fun r => (f r).1.re) (fun r => readout μ d (f r).1-z) i j =
        μ*(e-d) := by
    refine ⟨slope (f i).1 (f j).1,Wiring.Edge.mem (i := tick P (f i).1 (f j).1)
      ⟨(he' i).fst,(he' j).fst,ne_of_apply_ne _ hne,rfl⟩,?_⟩
    unfold time
    rw [sub_sub_sub_cancel_right,readout_sub hne,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
  refine ⟨fun i => (f i).1.re,fun i => readout μ d (f i).1-z,
    ⟨?_,?_,narrow_list he' ha' hs' hi' z,?_,?_⟩⟩
  · intro i
    refine ⟨(hP _ (he' i).fst).1.trans ?_,(hf i).2⟩
    exact_mod_cast (show B ≤ growth B H from Nat.le_add_right _ _)
  · intro i h₁ j h₂ hne
    have hj : f i ≠ f j := fun hh => hne (hi (mem_range.mpr h₁) (mem_range.mpr h₂) hh)
    rw [sub_sub_sub_cancel_right]
    exact hsep _ (hf i).1 _ (hf j).1 hj
  · intro i _ j _ hij hu
    obtain ⟨e,he₀,h₁⟩ := hh i j hij
    rw [h₁] at hu ⊢
    have hd' := (he' i).direction
    rw [ha' i] at hd'
    exact hg.near hd' (hw n) hr ht he₀ hu
  intro i _ k _ j _ hij hkj hu hv
  obtain ⟨e,he₀,h₁⟩ := hh i j hij
  obtain ⟨b,hb₀,h₂⟩ := hh k j hkj
  rw [h₁] at hu ⊢
  rw [h₂] at hv ⊢
  exact hg.near_pair (hw n) hr ht he₀ hb₀ hu hv

end Directions.BandGap.Escape28.Clock.Burst
