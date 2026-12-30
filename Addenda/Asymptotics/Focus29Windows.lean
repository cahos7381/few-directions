module

public import Addenda.Asymptotics.Focus29Sample

/-!
# Scale-free local obstruction for short integral combinations

Neither the scales nor the slopes have an upper bound. Each proposed
window has its own scale and generators. A positive fraction of long
pairs cannot have these windows, even when zero is an allowed value.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Burst

variable {P : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {s : (ℂ × ℂ) → ℝ} {v : ℕ → ℝ} {B C D H A L R T k q n M K i j b : ℕ}

theorem no_cover (α : Type) [Fintype α] (hd : 2 ≤ D) (hb : 0 < B) (hA : 0 < A)
    (hC : 0 < C) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 2 ≤ K ∧ 0 < N ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ (s : ℂ × ℂ → ℝ) (E : Finset (ℂ × ℂ)),
        (∀ e ∈ E, Located P B A C M s e ∧
          ∃ g : α → ℝ, Covers (slopeSet P) g K M (s e) (angle e)) →
        q*E.card < P.card^2 := by
  let H := reach (2*q) D (4*A)
  have hD : 0 < D := by omega
  have hh : 0 < growth B C H := by unfold growth; positivity
  have hh' : 0 < area B A C := by
    have := tau_pos hb
    unfold area
    positivity
  obtain ⟨L,hL,h⟩ := sparse A hd hb hq hC
  obtain ⟨n,h₀⟩ := obstruction α hh hh' hL (fun k => width_pos hb (height B C*L k))
  obtain ⟨M₀,N₀,h₁⟩ := h n
  let M := M₀+H*n+A*(n+1)+1
  let K := 1+(2*M+2*n+1)*(n+1)
  let N := N₀+2*q*(2*(4*A)+2)*(2*n)+1
  have hk : 2 ≤ K := by unfold K; nlinarith [Nat.zero_le (M*n)]
  refine ⟨M,K,N,by unfold M; omega,hk,by unfold N; omega,fun P hp hP hn hm hc s E he => ?_⟩
  have hn' : 0 < P.card := by unfold N at hn; omega
  by_contra! hg
  obtain ⟨U,hu,hw,u,ht⟩ := h₁ M (by unfold M; omega) P hp hP (by unfold N at hn; omega)
    hm hc s E (fun e h => (he e h).1)
  have hs : P.card^2 ≤ 2*q*U.card := by linarith only [hw,hg,Nat.zero_le (P.card^2)]
  obtain ⟨x,F,hF,hx,hap,a,ha,f,hi,hf⟩ :=
    star_sample (4*A) (n:=n) hp hD (show 0 < 2*q by positivity) hn'
      (by unfold N at hn; omega) hm hs (fun e h => (he e (hu h)).1.1)
  obtain ⟨g,hg'⟩ := (he a (hu (hF ha))).2
  obtain ⟨x',y',z',hxy⟩ := view_star (H:=H) hb hA hC hP hL (by unfold M; omega)
    (by unfold M; omega) (show 1+(2*M+2*n+1)*(n+1) ≤ K from le_rfl)
    (fun e h => (he e (hu (hF h))).1) (fun e h => ht e (hF h)) hx hap ha hg' hi hf
  exact h₀ g x' y' z' hxy

end Directions.BandGap.Escape28.Clock.Focus
