module

public import Lift30.Background.Rigidity.Escape28Speed
public import Addenda.Asymptotics.Escape28Sample

/-!
# A uniform sparse-window lemma with no alphabet bound
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {B D q : ℕ}

theorem sparse_calm (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) {C : ℕ} (hC : 0 < C) :
    ∃ T : ℕ → ℕ, (∀ k, 0 < T k) ∧ ∀ n : ℕ, ∃ M N : ℕ, 2*n < M ∧
      ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (μ : ℝ), 0 < μ → ∀ K Z : ℕ, 2 ≤ K →
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e ∧ Guarded (slopeSet P) Z K M μ (angle e) ∧
        Calm (slopeSet P) C M μ (angle e)) →
      ∃ A ⊆ E, 4*q*E.card ≤ 4*q*A.card+P.card^2 ∧ ∀ e ∈ A, SparseBoxes P B T μ n e := by
  obtain ⟨T,hT,h⟩ := sparse_common hd hb hq hC
  refine ⟨T,hT,fun n => ?_⟩
  obtain ⟨M,N,hr,hu⟩ := h n
  refine ⟨M,N,hr,fun P hp hP hn hm hc μ hμ K Z hk E he =>
    hu P hp hP hn hm hc μ E (fun e hx => ⟨(he e hx).1,?_⟩)⟩
  obtain ⟨_,hg,hv⟩ := he e hx
  exact fun L hL hR => hv.window hg hk hμ hL hR

end Directions.BandGap.Escape28.Clock
