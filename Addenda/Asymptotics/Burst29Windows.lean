module

public import Addenda.Asymptotics.Burst29Row

/-!
# A local obstruction allowing arbitrarily many almost zero gaps

Only the density at the center matters. This bound will itself be deduced
from a single count of the labels at unit distance for most centers.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

variable {B D q : ℕ}

theorem few_covers (α : Type) [Fintype α] (A : ℕ) (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 2 ≤ K ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e ∧ |angle e| ≤ B ∧
        Density (slopeSet P) A μ (angle e) ∧ ∃ g : α → ℝ, Covers (slopeSet P) g K M μ (angle e)) →
        q*E.card < P.card^2 := by
  let H := 4*q*D*(cap A+1)
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨T,hT,hs⟩ := sparse A hd hb hq (show 0 < speed B q by unfold speed; positivity)
  have hG : 0 < growth B H := by unfold growth; positivity
  obtain ⟨n,h₀⟩ := Steps.obstruction α hG (tau_pos hb) hT (fun k => width_pos hb (T k))
  obtain ⟨M,N,hr,h₁⟩ := hs n
  let K := 1+(2*M+2*n+1)*(n+1)
  let N' := 1+N+16*q*(2*M+1)+H*(2*n)
  have hk : 2 ≤ K := by unfold K; nlinarith [Nat.zero_le (M*n)]
  refine ⟨M,K,N',by omega,hk,fun P hp hP hn hm hc μ hμ hμ' E he => ?_⟩
  have hn' : 0 < P.card := by unfold N' at hn; omega
  by_contra! hg
  have he' : E.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hg
    exact (pow_pos hn' 2).not_ge hg)
  let r (e : ℂ × ℂ) := tick P e.1 e.2
  obtain ⟨w,hw₀,hmin⟩ := E.exists_min_image r he'
  obtain ⟨v,hv₀,hmax⟩ := E.exists_max_image r he'
  have hu₀ (e) (h : e ∈ E) : |dir (slopeSet P) (r e)| ≤ B := by
    change |dir (slopeSet P) (rank (slopeSet P) (angle e))| ≤ B
    rw [dir_rank (he e h).1.direction]
    exact (he e h).2.1
  obtain ⟨V,hv,hv',hV⟩ := isolate_calm (M:=M) (q:=q) (E:=E) (a:=r w) (b:=r v) hp
    (fun e h => (he e h).1.mem) (fun e h => ⟨hmin e h,hmax e h⟩)
    hb hμ hμ' (hmin v hv₀) (rank_lt (he v hv₀).1.direction)
    (abs_le.mp (hu₀ w hw₀)).1 (abs_le.mp (hu₀ v hv₀)).2 (by unfold N' at hn; omega)
  obtain ⟨Y,ha,ha',hY⟩ := h₁ P hp hP (by unfold N' at hn; omega) hm hc μ V
    (fun e h => ⟨(he e (hv h)).1,(he e (hv h)).2.2.1,hV e h⟩)
  have hdense : P.card^2 ≤ 4*q*Y.card := by linarith only [hg,hv',ha',Nat.zero_le (P.card^2)]
  have hAE : Y ⊆ E := ha.trans hv
  obtain ⟨d,F,hf,hnF,hdF⟩ := choose_row
    (fun e h => (he e (hAE h)).1.mem) hn' hm hdense
  have hf' : F.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by
    intro hh
    rw [hh,mul_zero] at hnF
    exact hn'.not_ge hnF))
  obtain ⟨e,hₑ⟩ := hf'
  obtain ⟨_,h₂,hw,g,h₃⟩ := he e (hAE (hf hₑ))
  rw [hdF e hₑ] at h₂ hw h₃
  obtain ⟨U,hu,hc',hsep⟩ := separated_row hp hb hw
    (fun f h => (he f (hAE (hf h))).1) hdF
  have hnU : P.card ≤ H*U.card := by
    unfold H
    rw [mul_assoc (4*q*D)]
    exact hnF.trans (Nat.mul_le_mul_left _ hc')
  have hl : 2*n ≤ U.card :=
    Nat.le_of_mul_le_mul_left (le_trans (by unfold N' at hn; omega) hnU) hH
  have hu' : U.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by
    intro hh
    rw [hh,mul_zero] at hnU
    exact hn'.not_ge hnU))
  obtain ⟨x,y,hxy⟩ := patch_of_row hp hb hP hμ hμ' hr le_rfl h₂ hw h₃
    (fun f h => (he f (hAE (hf (hu h)))).1) (fun f h => hdF f (hu h)) hsep
    (fun f h => hY f (hf (hu h))) hnU hl hu'
  exact h₀ g x y hxy

end Directions.BandGap.Escape28.Clock.Burst
