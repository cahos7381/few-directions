module

public import Addenda.Asymptotics.Steps28Windows

/-!
# Local choices of both scale and generators

A common exceptional set may consist of bad gaps and partition boundaries.
Away from it, the generators need only work within a fixed distance of the
center rank and may change from one center to the next.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Steps

open scoped Classical

variable {α : Type} [Fintype α] {g : α → ℝ} {S : Finset ℝ}
    {d e f μ t : ℝ} {a b i j Z K M n : ℕ}
variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {B D q : ℕ}

theorem Fits.scale (h : Fits S g K M μ d) (hm : 0 < μ) {ν : ℝ} (hμ : μ ≤ ν) :
    Fits S (fun i => ν/μ*g i) K M ν d := by
  refine ⟨h.mem,h.left,h.right,fun i hi hj => ?_⟩
  have ht := (h.gaps i hi hj).scale ((one_le_div hm).mpr hμ)
  rwa [gap,← mul_assoc,div_mul_cancel₀ _ hm.ne'] at ht

theorem place (hd : d ∈ S) (hl : a ≤ rank S d) (hu : rank S d ≤ b) (hb : b < S.card)
    {U : Finset ℕ} (h : rank S d ∉ buffer (insert a (insert b U)) M)
    (hf : ∀ i ∈ Ico a b, i ∉ U → rank S d ≤ i+M → i < rank S d+M → Fit g K (gap S μ i)) :
    Fits S g K M μ d := by
  let V := insert a (insert b U)
  have hs (i) (hi : i ∈ V) : rank S d+M < i ∨ i+M < rank S d := by
    by_contra! hc
    exact h (mem_biUnion.mpr ⟨i,hi,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
  have ha := hs a (by simp [V])
  have hb' := hs b (by simp [V])
  refine ⟨hd,by omega,by omega,fun i hi hj => ?_⟩
  refine hf i (mem_Ico.mpr ⟨by omega,by omega⟩) ?_ hi hj
  intro h'
  have := hs i (mem_insert_of_mem (mem_insert_of_mem h'))
  omega

theorem clear (hp : Wiring.Regular P) (he : E ⊆ Sectors.pairs P)
    {U : Finset ℕ} (hk : 8*q*(2*M+1) ≤ K) (hn : 16*q*(2*M+1) ≤ P.card)
    (hd : K*U.card < P.card) (a b : ℕ) :
    ∃ A ⊆ E, 4*q*E.card ≤ 4*q*A.card+P.card^2 ∧
      ∀ e ∈ A, tick P e.1 e.2 ∉ buffer (insert a (insert b U)) M := by
  let Z := U
  let U := insert a (insert b Z)
  let I := buffer U M
  let F := E.filter fun e => tick P e.1 e.2 ∈ I
  have hs : F ⊆ E := filter_subset ..
  have hI : 4*q*I.card ≤ P.card := by
    have hu : U.card ≤ Z.card+2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le b Z) 1)
    have hv' := (buffer_card U M).trans (Nat.mul_le_mul_right _ hu)
    have ha : 8*q*(2*M+1)*Z.card < P.card := (Nat.mul_le_mul_right _ hk).trans_lt hd
    change 4*q*(buffer U M).card ≤ P.card
    linarith only [Nat.mul_le_mul_left (4*q) hv',ha,hn]
  have hf := bounded_ticks (E := F) (I := I) hp (hs.trans he) fun _ h => (mem_filter.mp h).2
  refine ⟨E \ F,sdiff_subset,?_,?_⟩
  · linarith only [Nat.mul_le_mul_left P.card hI,Nat.mul_le_mul_left (4*q) hf,
      congrArg (4*q * ·) (card_sdiff_add_card_eq_card hs)]
  intro e hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  exact fun h => hx' (mem_filter.mpr ⟨hx,h⟩)

theorem local_exceptions (α : Type) [Fintype α] (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 2 ≤ K ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ a b : ℕ, b < (slopeSet P).card →
      ∀ E : Finset (ℂ × ℂ), P.card^2 ≤ q*E.card →
      (∀ e ∈ E, Long P B e ∧ |angle e| ≤ B ∧ a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) →
      ∀ U : Finset ℕ,
      (∀ e ∈ E, ∃ μ : ℝ, 0 < μ ∧ μ ≤ B*(P.card:ℝ) ∧ ∃ g : α → ℝ,
        ∀ i ∈ Ico a b, i ∉ U → tick P e.1 e.2 ≤ i+M → i < tick P e.1 e.2+M →
          Fit g K (gap (slopeSet P) μ i)) → P.card ≤ K*U.card := by
  obtain ⟨M,L,N,hr,hl,h⟩ := few_windows α hd hb (show 0 < 2*q by positivity)
  let K := L+8*q*(2*M+1)
  let N' := N+16*q*(2*M+1)+1
  have hk : L ≤ K := Nat.le_add_right _ _
  refine ⟨M,K,N',hr,hl.trans hk,fun P hp hP hn hm hc a b hB E hg he U hu => ?_⟩
  have hn' : 0 < P.card := by unfold N' at hn; omega
  by_contra! hbad
  obtain ⟨A,ha,ha',hA⟩ := clear (q:=q) (M:=M) hp (fun e h => (he e h).1.mem)
    (by unfold K; omega) (by unfold N' at hn; omega) hbad a b
  have he' (e) (he₀ : e ∈ A) : Long P B e ∧ |angle e| ≤ B ∧
      ∃ g : α → ℝ, Fits (slopeSet P) g L M (B*(P.card:ℝ)) (angle e) := by
    obtain ⟨he₁,he₂,he₃,he₄⟩ := he e (ha he₀)
    obtain ⟨μ,hμ,hμ',g,hg'⟩ := hu e (ha he₀)
    have hh := place he₁.direction he₃ he₄ hB (hA e he₀)
      (fun i hi h₁ h₂ h₃ => (hg' i hi h₁ h₂ h₃).weaken hk)
    exact ⟨he₁,he₂,_,hh.scale hμ hμ'⟩
  have hu' := h P hp hP (by unfold N' at hn; omega) hm hc _ (by positivity) le_rfl A he'
  linarith only [hg,ha',hu',Nat.zero_le (P.card^2)]

end Directions.BandGap.Escape28.Clock.Steps
