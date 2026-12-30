module

public import Addenda.Asymptotics.Steps28Macro

/-!
# Counting ranks near a direction with bounded local multiplicity

A label is light if the number of labels within one rescaled unit is at
most H. Apart from a small number of light labels, the number of all ranks
one can cross in R units is at most a constant times R+1 on either side.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

variable {S U : Finset ℝ} {μ d e a b : ℝ} {H A R W L : ℕ}

def Light (S : Finset ℝ) (H : ℕ) (μ d : ℝ) : Prop :=
  (S.filter fun e => |μ*(e-d)| ≤ 1).card ≤ H

def Density (S : Finset ℝ) (A : ℕ) (μ d : ℝ) : Prop :=
  ∀ (R : ℕ), ∀ e ∈ S, |μ*(e-d)| ≤ R →
    rank S e ≤ rank S d+A*(R+1) ∧ rank S d ≤ rank S e+A*(R+1)

theorem ordered (hd : d ∈ S) (he : e ∈ S) (h : rank S d ≤ rank S e) : d ≤ e := by
  have hh := dir_mono h (rank_lt he)
  rwa [dir_rank hd,dir_rank he] at hh

theorem light_interval (hm : 0 < μ) (ha : a ∈ S) (hb : b ∈ S) (ht : μ*(b-a) ≤ R)
    (hu : ∀ x ∈ U, x ∈ S ∧ Light S H μ x ∧ rank S a ≤ rank S x ∧ rank S x ≤ rank S b) :
    U.card ≤ H*(R+1) := by
  let p (x : ℝ) := ⌊μ*(x-a)⌋₊
  have hp (x) (hx : x ∈ U) : (p x:ℝ) ≤ μ*(x-a) ∧ μ*(x-a) < (p x:ℝ)+1 := by
    obtain ⟨hs,_,h₁,_⟩ := hu x hx
    exact ⟨Nat.floor_le (mul_nonneg hm.le (sub_nonneg.mpr (ordered ha hs h₁))),
      Nat.lt_floor_add_one _⟩
  have hi : U.image p ⊆ range (R+1) := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨hs,_,_,h₂⟩ := hu x hx
    have he : (p x:ℝ) ≤ R := (hp x hx).1.trans
      ((mul_le_mul_of_nonneg_left (sub_le_sub (ordered hs hb h₂) (le_refl a)) hm.le).trans ht)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp he))
  have hb' : (U.image p).card ≤ R+1 := by simpa using card_le_card hi
  refine le_trans ?_ (Nat.mul_le_mul_left H hb')
  apply card_le_mul_card_image U
  intro i hi'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
  apply le_trans _ (hu x hx).2.1
  apply card_le_card
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hh := hp y hy
  rw [hy'] at hh
  refine mem_filter.mpr ⟨(hu y hy).1,abs_le.mpr ?_⟩
  constructor <;> linarith only [hh.1,hh.2,(hp x hx).1,(hp x hx).2]

theorem budget (p : ℝ → ℕ) (V : Finset ℝ) (L W : ℕ)
    (hv : ∀ x ∈ V, ∃ j ≤ L, p x ≤ j ∧
      W*(V.filter fun y => p x ≤ p y ∧ p y ≤ j).card+p x ≤ j) :
    ∀ l ≤ L, (∀ x ∈ V, l ≤ p x) → W*V.card+l ≤ L := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro l hl hp
    rcases V.eq_empty_or_nonempty with rfl|h
    · simpa using hl
    obtain ⟨x,hx,hmin⟩ := V.exists_min_image p h
    obtain ⟨j,hj,he,hk⟩ := hv x hx
    let T := V.filter fun y => j < p y
    have hs : T ⊆ V := filter_subset ..
    have hT : T ⊂ V := ⟨hs,fun h => he.not_gt (mem_filter.mp (h hx)).2⟩
    have hv' (a) (ha : a ∈ T) :
        ∃ u ≤ L, p a ≤ u ∧ W*(T.filter fun y => p a ≤ p y ∧ p y ≤ u).card+p a ≤ u := by
      obtain ⟨u,hu,hu',h⟩ := hv a (hs ha)
      exact ⟨u,hu,hu',(Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hs))) _).trans h⟩
    have hf := ih T hT hv' j hj (fun _ h => (mem_filter.mp h).2.le)
    have hi : V \ T ⊆ V.filter (fun y => p x ≤ p y ∧ p y ≤ j) := by
      intro y hy
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨hy,hmin y hy,le_of_not_gt fun h => hy' (mem_filter.mpr ⟨hy,h⟩)⟩
    linarith only [congrArg (W * ·) (card_sdiff_add_card_eq_card hs),
      Nat.mul_le_mul_left W (card_le_card hi),hp x hx,hf,hk]

theorem few_low (hm : 0 < μ) (H W : ℕ) (S : Finset ℝ) :
    W*(S.filter fun d => Light S H μ d ∧ ¬Density S (W*H) μ d).card ≤ 2*S.card := by
  let U := S.filter fun d => Light S H μ d
  let X := U.filter fun d => ∃ R : ℕ, ∃ e ∈ S, |μ*(e-d)| ≤ R ∧
    rank S d+W*H*(R+1) < rank S e
  let Y := U.filter fun d => ∃ R : ℕ, ∃ e ∈ S, |μ*(e-d)| ≤ R ∧
    rank S e+W*H*(R+1) < rank S d
  have hu : (S.filter fun d => Light S H μ d ∧ ¬Density S (W*H) μ d) ⊆ X ∪ Y := by
    intro d hd
    obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hd
    have hh : d ∈ U := mem_filter.mpr ⟨hd,h₁⟩
    unfold Density at h₂
    push Not at h₂
    obtain ⟨R,e,he,hr,h₂⟩ := h₂
    by_cases h : rank S e ≤ rank S d+W*H*(R+1)
    · exact mem_union_right _ (mem_filter.mpr ⟨hh,R,e,he,hr,h₂ h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hh,R,e,he,hr,lt_of_not_ge h⟩)
  have hx : W*X.card ≤ S.card := by
    rw [← Nat.add_zero (W*X.card)]
    refine budget (rank S) X S.card W ?_ 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro d hd
    obtain ⟨hd,R,e,he,ht,h⟩ := mem_filter.mp hd
    refine ⟨rank S e,(rank_lt he).le,by omega,?_⟩
    have hh := light_interval (H:=H) hm (mem_filter.mp hd).1 he (le_trans (le_abs_self _) ht)
      (U := X.filter fun y => rank S d ≤ rank S y ∧ rank S y ≤ rank S e) (by
        intro y hy
        obtain ⟨hy,h₁,h₂⟩ := mem_filter.mp hy
        obtain ⟨hy,h₃⟩ := mem_filter.mp (mem_filter.mp hy).1
        exact ⟨hy,h₃,h₁,h₂⟩)
    linarith only [Nat.mul_le_mul_left W hh,h]
  have hy : W*Y.card ≤ S.card := by
    rw [← Nat.add_zero (W*Y.card)]
    let p (d : ℝ) := S.card-rank S d
    refine budget p Y S.card W ?_ 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro d hd
    obtain ⟨hd,R,e,he,ht,h⟩ := mem_filter.mp hd
    have hd' := (mem_filter.mp hd).1
    have hb := rank_lt hd'
    have hc := rank_lt he
    refine ⟨p e,Nat.sub_le _ _,by unfold p; omega,?_⟩
    have ht' : μ*(d-e) ≤ R := by linarith only [(abs_le.mp ht).1]
    have hh := light_interval (H:=H) hm he hd' ht'
      (U := Y.filter fun y => p d ≤ p y ∧ p y ≤ p e) (by
        intro y hy
        obtain ⟨hy,h₁,h₂⟩ := mem_filter.mp hy
        obtain ⟨hy,h₃⟩ := mem_filter.mp (mem_filter.mp hy).1
        have := rank_lt hy
        unfold p at h₁ h₂
        exact ⟨hy,h₃,by omega,by omega⟩)
    have h' : W*H*(R+1)+p d ≤ p e := by unfold p; omega
    linarith only [Nat.mul_le_mul_left W hh,h']
  apply le_trans (Nat.mul_le_mul_left W ((card_le_card hu).trans (card_union_le X Y)))
  linarith only [hx,hy]

end Directions.BandGap.Escape28.Clock.Burst
