module

public import Lift30.Background.Rigidity.Escape28Crowding

/-!
# Pruning by ranked defects and choosing one heavily used direction
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {S : Finset ℝ} {d μ : ℝ}
    {a b i B K M D q : ℕ}

def buffer (U : Finset ℕ) (M : ℕ) := U.biUnion fun j => Icc (j-M) (j+M)

theorem buffer_card (U : Finset ℕ) (M : ℕ) : (buffer U M).card ≤ U.card*(2*M+1) := by
  unfold buffer
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (2*M+1) _).trans
  · rw [smul_eq_mul]
  intro j _
  rw [Nat.card_Icc]
  omega

theorem safe (hd : d ∈ S) (hl : a ≤ rank S d) (hu : rank S d ≤ b) (hb : b < S.card)
    (h : rank S d ∉ buffer (insert a (insert b (defects S B K μ a b))) M) :
    Guarded S B K M μ d := by
  let U := insert a (insert b (defects S B K μ a b))
  have hs (i) (hi : i ∈ U) : rank S d+M < i ∨ i+M < rank S d := by
    by_contra! hc
    exact h (mem_biUnion.mpr ⟨i,hi,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
  have ha := hs a (by simp [U])
  have hb' := hs b (by simp [U])
  refine ⟨hd,by omega,by omega,fun i hi hj => ?_⟩
  by_contra hne
  have hm : i ∈ defects S B K μ a b := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hne⟩
  have := hs i (mem_insert_of_mem (mem_insert_of_mem hm))
  omega

theorem first_injective (hp : Wiring.Regular P) (he : E ⊆ Sectors.pairs P)
    (hi : ∀ e ∈ E, tick P e.1 e.2 = i) : Set.InjOn (Prod.fst : ℂ × ℂ → ℂ) ↑E := by
  rintro ⟨x,y⟩ h₁ ⟨a,b⟩ h₂ hx
  change x = a at hx
  subst a
  have hg (e) (h : e ∈ E) : Wiring.Edge P i e.1 e.2 := by
    obtain ⟨hm,hl⟩ := mem_filter.mp (he h)
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact ⟨hx,hy,ne_of_apply_ne _ hl.ne,hi e h⟩
  exact Prod.ext rfl (hp.unique (hg _ h₁) (hg _ h₂))

theorem bounded_ticks (hp : Wiring.Regular P) (he : E ⊆ Sectors.pairs P)
    {I : Finset ℕ} (hi : ∀ e ∈ E, tick P e.1 e.2 ∈ I) :
    E.card ≤ P.card*I.card := by
  let f (e : ℂ × ℂ) := tick P e.1 e.2
  have hm : E.image f ⊆ I := image_subset_iff.mpr hi
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card hm))
  apply card_le_mul_card_image E
  intro i _
  apply card_le_card_of_injOn Prod.fst
  · intro e h
    exact (mem_product.mp (mem_filter.mp (he (mem_filter.mp h).1)).1).1
  exact first_injective (i := i) hp ((filter_subset ..).trans he) fun _ h => (mem_filter.mp h).2

theorem prune (hp : Wiring.Regular P) (he : E ⊆ Sectors.pairs P)
    (hv : ∀ e ∈ E, a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) (hb : b < (slopeSet P).card)
    (hk : 8*q*(2*M+1) ≤ K) (hn : 16*q*(2*M+1) ≤ P.card)
    (hd : K*(defects (slopeSet P) B K μ a b).card < P.card) :
    ∃ A ⊆ E, 4*q*E.card ≤ 4*q*A.card+P.card^2 ∧
      ∀ e ∈ A, Guarded (slopeSet P) B K M μ (angle e) := by
  let Z := defects (slopeSet P) B K μ a b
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
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (he hx)
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
  exact safe (slope_mem h₃ h₄ h₂) (hv e hx).1 (hv e hx).2 hb
    (fun hh => hx' (mem_filter.mpr ⟨hx,hh⟩))

theorem choose_row (he : E ⊆ Sectors.pairs P) (hn : 0 < P.card)
    (hm : (lines P).card ≤ D*P.card) (hg : P.card^2 ≤ q*E.card) :
    ∃ d, ∃ A ⊆ E, P.card ≤ (q*D)*A.card ∧ ∀ e ∈ A, angle e = d := by
  have h₁ : E.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hg
    exact (pow_pos hn 2).not_ge hg)
  let Z := E.image angle
  have h₂ : Z ⊆ slopeSet P := by
    apply image_subset_iff.mpr
    intro e hx
    obtain ⟨hx,hl⟩ := mem_filter.mp (he hx)
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    exact slope_mem ha hb hl
  have h₃ : Z.card ≤ D*P.card := by
    apply (card_le_card h₂).trans
    rw [card_lines] at hm
    exact card_image_le.trans hm
  let F (d : ℝ) := E.filter fun e => angle e = d
  obtain ⟨d,_,hd⟩ := Z.exists_max_image (fun d => (F d).card) (h₁.image _)
  have h₄ : E.card ≤ (F d).card*(D*P.card) := (card_le_mul_card_image E _ hd).trans
    (Nat.mul_le_mul_left _ h₃)
  refine ⟨d,F d,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  exact Nat.le_of_mul_le_mul_left (by linarith only [hg,Nat.mul_le_mul_left q h₄]) hn

end Directions.BandGap.Escape28.Clock
