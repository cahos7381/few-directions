module

public import Addenda.Asymptotics.Steps28Row

/-!
# The weighted mass of all successful windows tends to zero

The rank radius and precision are fixed before the point set. Each
successful direction may have its own real generators, with no common
upper bound, separation or arithmetic condition.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Steps

open scoped Classical

variable {B D q : ℕ}

theorem few_windows (α : Type) [Fintype α] (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 2 ≤ K ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e ∧ |angle e| ≤ B ∧
        ∃ g : α → ℝ, Fits (slopeSet P) g K M μ (angle e)) → q*E.card < P.card^2 := by
  let H := 4*q*D
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨T,hT,hs⟩ := sparse_calm hd hb hq (show 0 < speed B q by unfold speed; positivity)
  have hG : 0 < growth B H := by unfold growth; positivity
  obtain ⟨n,h₀⟩ := obstruction α hG (tau_pos hb) hT (fun k => width_pos hb (T k))
  obtain ⟨M,N,hr,h₁⟩ := hs n
  let K := 1+(2*n+1)*(n+1)
  let N' := 1+N+16*q*(2*M+1)+H*(2*n)
  have hk : 2 ≤ K := by unfold K; nlinarith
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
  have hw (e) (h : e ∈ E) : Guarded (slopeSet P) (rounded (slopeSet P) μ) 2 M μ (angle e) := by
    obtain ⟨g,hg'⟩ := (he e h).2.2
    exact hg'.guarded hk
  obtain ⟨A,ha,ha',hA⟩ := h₁ P hp hP (by unfold N' at hn; omega) hm hc μ hμ 2
    (rounded (slopeSet P) μ) le_rfl V
    (fun e h => ⟨(he e (hv h)).1,hw e (hv h),hV e h⟩)
  have hdense : P.card^2 ≤ 4*q*A.card := by linarith only [hg,hv',ha',Nat.zero_le (P.card^2)]
  have hAE : A ⊆ E := ha.trans hv
  obtain ⟨d,F,hf,hnF,hdF⟩ := choose_row
    (fun e h => (he e (hAE h)).1.mem) hn' hm hdense
  change P.card ≤ H*F.card at hnF
  have hf' : F.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by
    intro hh
    rw [hh,mul_zero] at hnF
    exact hn'.not_ge hnF))
  obtain ⟨e,hₑ⟩ := hf'
  have hl : 2*n ≤ F.card :=
    Nat.le_of_mul_le_mul_left (le_trans (by unfold N' at hn; omega) hnF) hH
  obtain ⟨_,h₂,g,h₃⟩ := he e (hAE (hf hₑ))
  rw [hdF e hₑ] at h₂ h₃
  obtain ⟨x,y,hxy⟩ := patch_of_row hp hb hP hμ hμ' hk hr le_rfl
    h₂ h₃ (fun f h => (he f (hAE (hf h))).1) hdF (fun f h => hA f (hf h)) hnF hl ⟨e,hₑ⟩
  exact h₀ g x y hxy

end Directions.BandGap.Escape28.Clock.Steps
