module

public import Addenda.Asymptotics.Escape28Center
public import Lift30.Background.Rigidity.Escape28ClockRows

/-!
# Extracting a microscopic sample from a single actual slope

No independent choice of angle and intercept is used. The subset of edges
is fixed beforehand. The center is chosen among its intercepts in that row.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {T : ℕ → ℕ} {f : ℕ → ℂ × ℂ}
    {μ d : ℝ} {B H n K M Z : ℕ}

/-- One growth constant works for every finite list length. -/
def growth (B H : ℕ) := B+4*B*(B+B^2)*H

theorem readout_bound (hP : Bounded P B) (hd : |d| ≤ B)
    (hm : 0 < μ) (hμ : μ ≤ B*(P.card:ℝ)) {x : ℂ} (hx : x ∈ P) :
    |readout μ d x| ≤ B*(B+(B:ℝ)^2)*P.card := by
  unfold readout level
  rw [abs_mul,abs_of_pos hm]
  have h := (abs_sub x.im (d*x.re)).trans (add_le_add (hP x hx).2
    (show |d*x.re| ≤ (B:ℝ)*B by
      rw [abs_mul]
      exact mul_le_mul hd (hP x hx).1 (abs_nonneg _) (Nat.cast_nonneg _)))
  apply (mul_le_mul hμ h (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem growth_bound (hP : Bounded P B) (hd : |d| ≤ B)
    (hm : 0 < μ) (hμ : μ ≤ B*(P.card:ℝ)) (he : ∀ e ∈ E, Long P B e)
    (hn : P.card ≤ H*E.card) (a : ℂ × ℂ) (ha : a ∈ E) (b : ℂ × ℂ) (hb : b ∈ E) :
    2*(readout μ d a.1-readout μ d b.1) ≤ growth B H*(E.card:ℝ) := by
  have h₁ := (abs_le.mp (readout_bound hP hd hm hμ (he a ha).fst)).2
  have h₂ := (abs_le.mp (readout_bound hP hd hm hμ (he b hb).fst)).1
  have hn' : (P.card:ℝ) ≤ H*(E.card:ℝ) := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left hn' (show 0 ≤ (B:ℝ)*(B+(B:ℝ)^2) by positivity)
  unfold growth
  push_cast
  linarith only [h₁,h₂,hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (Nat.cast_nonneg (α:=ℝ) E.card)]

theorem narrow_list (he : ∀ i, Long P B (f i)) (hd : ∀ i, angle (f i) = d)
    (hs : ∀ i, SparseBoxes P B T μ n (f i))
    (hi : Set.InjOn (fun i => (f i).1) ↑(range n))
    (z : ℝ) (k : ℕ) (hk : k ≤ n) (A : Finset ℕ) (ha : A ⊆ range n) :
    Narrow (fun i => (f i).1.re) (fun i => readout μ d (f i).1-z) k (T k) (width B (T k)) A := by
  intro hw
  rcases A.eq_empty_or_nonempty with rfl|h
  · simp
  obtain ⟨i,hA⟩ := h
  have hh : A.card ≤ (box P B (T k) μ (f i)).card := by
    apply card_le_card_of_injOn (fun j => (f j).1) _ (hi.mono (coe_subset.mpr ha))
    intro j hj
    obtain ⟨h₁,h₂⟩ := hw j hj i hA
    rw [sub_sub_sub_cancel_right] at h₂
    exact mem_filter.mpr ⟨(he j).fst,h₁,by rwa [hd i]⟩
  exact (Nat.mul_le_mul_left k hh).trans (hs i k hk)

theorem sample_of_row (hp : Wiring.Regular P) (hb : 0 < B) (hP : Bounded P B)
    (hm : 0 < μ) (hμ : μ ≤ B*(P.card:ℝ)) (hk : 2 ≤ K) (hr : 2*n < M)
    (ht : M*(n+1) ≤ K) (hd : |d| ≤ B) (hg : Guarded (slopeSet P) Z K M μ d)
    (he : ∀ e ∈ E, Long P B e) (ha : ∀ e ∈ E, angle e = d)
    (hs : ∀ e ∈ E, SparseBoxes P B T μ n e)
    (hn : P.card ≤ H*E.card) (hl : 2*n ≤ E.card) (hE : E.Nonempty) :
    ∃ x y, Sample (growth B H) (τ B) T (fun k => width B (T k)) n x y := by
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
  refine ⟨fun i => (f i).1.re,fun i => readout μ d (f i).1-z,
    ⟨?_,?_,narrow_list he' ha' hs' hi' z,?_⟩⟩
  · intro i
    refine ⟨(hP _ (he' i).fst).1.trans ?_,(hf i).2⟩
    exact_mod_cast (show B ≤ growth B H from Nat.le_add_right _ _)
  · intro i h₁ j h₂ hne
    have hj : (f i).1 ≠ (f j).1 := fun hh => hne (hi' (mem_range.mpr h₁) (mem_range.mpr h₂) hh)
    have ht' := (he' j).separated (μ:=μ) hp hb
      (by rw [ha' j]; exact fun _ h hy => hg.iso hk hm (by omega) h hy) (he' i).fst hj
    rw [ha' j] at ht'
    rwa [sub_sub_sub_cancel_right]
  intro i _ j _ hne
  have hh : slope (f i).1 (f j).1 ∈ slopeSet P :=
    Wiring.Edge.mem (i := tick P (f i).1 (f j).1)
      ⟨(he' i).fst,(he' j).fst,ne_of_apply_ne _ hne,rfl⟩
  rw [sub_sub_sub_cancel_right,readout_sub hne,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
  exact hg.approx hk hm hr ht hh

end Directions.BandGap.Escape28.Clock
