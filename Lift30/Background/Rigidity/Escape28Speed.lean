module

public import Lift30.Background.Rigidity.Escape28Maximal
public import Lift30.Background.Rigidity.Escape28ClockRows

/-!
# Uniform local speeds on most of a bounded slope interval
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {S : Finset ℝ} {d μ : ℝ}
    {a b B K M Z C q : ℕ}

def Calm (S : Finset ℝ) (C M : ℕ) (μ d : ℝ) : Prop :=
  ∀ L ≤ M, ∀ e ∈ S, rank S e ≤ rank S d+L → rank S d ≤ rank S e+L → |μ*(e-d)| ≤ C*(L:ℝ)

def rushed (S : Finset ℝ) (C a b M : ℕ) (μ : ℝ) :=
  exceptional (fun i => μ*dir S i) C a b ∪ buffer {a,b} M

theorem calm (hd : d ∈ S) (ha : a ≤ rank S d) (hb : rank S d ≤ b)
    (hm : 0 < μ) (h : rank S d ∉ rushed S C a b M μ) : Calm S C M μ d := by
  have hl : a+M < rank S d := by
    by_contra! he
    exact h (mem_union_right _ (mem_biUnion.mpr
      ⟨a,by simp,mem_Icc.mpr ⟨by omega,he⟩⟩))
  have hr : rank S d+M < b := by
    by_contra! he
    exact h (mem_union_right _ (mem_biUnion.mpr
      ⟨b,by simp,mem_Icc.mpr ⟨by omega,by omega⟩⟩))
  intro L hL e he hu hv
  have hi : rank S d ∈ Icc a b := mem_Icc.mpr ⟨ha,hb⟩
  rcases lt_trichotomy d e with p|rfl|p
  · have hp := rank_strict hd p
    have hu' : (rank S e:ℝ)-(rank S d:ℝ) ≤ L := by
      have : (rank S e:ℝ) ≤ (rank S d:ℝ)+L := by exact_mod_cast hu
      linarith only [this]
    rw [abs_of_nonneg (mul_nonneg hm.le (sub_nonneg.mpr p.le))]
    by_contra! hlt
    apply h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,?_⟩)))
    refine ⟨rank S e,hp,by omega,?_⟩
    simp only [dir_rank hd,dir_rank he]
    linarith only [hlt,mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) C)]
  · rw [sub_self,mul_zero,abs_zero]
    positivity
  have hp := rank_strict he p
  have hv' : (rank S d:ℝ)-(rank S e:ℝ) ≤ L := by
    have : (rank S d:ℝ) ≤ (rank S e:ℝ)+L := by exact_mod_cast hv
    linarith only [this]
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr p.le))]
  by_contra! hlt
  apply h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,?_⟩)))
  refine ⟨rank S e,by omega,hp,?_⟩
  simp only [dir_rank hd,dir_rank he]
  linarith only [hlt,mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (α:=ℝ) C)]

def speed (B q : ℕ) := 32*q*B^2

theorem limit_speed (hb : 0 < B) (hm : 0 < μ) (hμ : μ ≤ B*(P.card:ℝ))
    (hab : a ≤ b) (hs : b < S.card) (ha : -(B:ℝ) ≤ dir S a) (hc : dir S b ≤ B)
    (hn : 16*q*(2*M+1) ≤ P.card) :
    4*q*(rushed S (speed B q) a b M μ).card ≤ P.card := by
  let V := exceptional (fun i => μ*dir S i) (speed B q) a b
  have he : 8*q*V.card ≤ P.card := by
    have hh := maximal (f := fun i => μ*dir S i) hab
      (fun i j _ h h' => mul_le_mul_of_nonneg_left (dir_mono h (h'.trans_lt hs)) hm.le) (speed B q)
    change (speed B q:ℝ)*V.card ≤ _ at hh
    unfold speed at hh
    push_cast at hh
    have ht : (8:ℝ)*q*V.card ≤ P.card := by
      apply le_of_mul_le_mul_left _ (show 0 < 4*(B:ℝ)^2 by positivity)
      linarith only [hh,mul_le_mul_of_nonneg_left ha hm.le,mul_le_mul_of_nonneg_left hc hm.le,
        mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (α:=ℝ) B)]
    exact_mod_cast ht
  have h₂ : (buffer {a,b} M).card ≤ 2*(2*M+1) := by
    apply (buffer_card _ _).trans
    apply Nat.mul_le_mul_right
    simpa using card_insert_le a ({b} : Finset ℕ)
  unfold rushed
  apply (Nat.mul_le_mul_left (4*q) (card_union_le V (buffer {a,b} M))).trans
  linarith only [he,hn,Nat.mul_le_mul_left (8*q) h₂]

theorem isolate_calm (hp : Wiring.Regular P) (he : E ⊆ Sectors.pairs P)
    (hv : ∀ e ∈ E, a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b)
    (hb : 0 < B) (hm : 0 < μ) (hμ : μ ≤ B*(P.card:ℝ))
    (hab : a ≤ b) (hs : b < (slopeSet P).card)
    (ha : -(B:ℝ) ≤ dir (slopeSet P) a) (hc : dir (slopeSet P) b ≤ B)
    (hn : 16*q*(2*M+1) ≤ P.card) :
    ∃ A ⊆ E, 4*q*E.card ≤ 4*q*A.card+P.card^2 ∧
      ∀ e ∈ A, Calm (slopeSet P) (speed B q) M μ (angle e) := by
  let I := rushed (slopeSet P) (speed B q) a b M μ
  let F := E.filter fun e => tick P e.1 e.2 ∈ I
  have hf : F ⊆ E := filter_subset ..
  have hi := limit_speed hb hm hμ hab hs ha hc hn
  change 4*q*I.card ≤ P.card at hi
  have hu := bounded_ticks (E := F) (I := I) hp (hf.trans he) fun _ h => (mem_filter.mp h).2
  refine ⟨E \ F,sdiff_subset,?_,?_⟩
  · linarith only [Nat.mul_le_mul_left P.card hi,Nat.mul_le_mul_left (4*q) hu,
      congrArg (4*q * ·) (card_sdiff_add_card_eq_card hf)]
  intro e hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (he hx)
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
  exact calm (slope_mem h₃ h₄ h₂) (hv e hx).1 (hv e hx).2 hm
    (fun hh => hx' (mem_filter.mpr ⟨hx,hh⟩))

theorem Calm.window {L R : ℕ} (h : Calm S C M μ d)
    (hg : Guarded S Z K M μ d) (hk : 2 ≤ K) (hm : 0 < μ)
    (hl : L ≤ M) (hr : 2*R < M) : Window S L (C*L) R μ d := by
  have h₁ := hg.window hk hm hl le_rfl hr
  exact ⟨h₁.mem,by simpa using h L hl,h₁.count,h₁.iso⟩

end Directions.BandGap.Escape28.Clock
