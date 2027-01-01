/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.OneSide
public import Frontier.Flows.WildOrder

/-!
# One-sided gaps from physical contacts on two sides

A small set of nearby class members gives a gap with cost linear in
their rank interval. The statement allows all physical ties at x.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles.OneSide

open Wiring Rank.Projection
variable {P : Finset ℂ} {M t : ℕ} {j : ℤ}
  {x y u a b : ℂ} {A Λ ε θ τ : ℝ} {W : ℕ → ℝ}

def slot (P : Finset ℂ) (t : ℕ) (x : ℂ) := spot P (t * slots P) x

theorem slot_order (hc : Rank.Projection.Clean P) (hj : Raw.valid P j)
    (hx : x ∈ P) (hy : y ∈ P) (hh : slot P (Raw.column P j) x ≤ slot P (Raw.column P j) y) :
    row P (Raw.column P j) x ≤ row P (Raw.column P j) y := by
  rcases hh.eq_or_lt with h|h
  · exact (hc.place_inj _ hx hy h) ▸ le_rfl
  have h' := Raw.level_order hc hj (place_live hc (Rank.Projection.first P) hx)
    (place_live hc (Rank.Projection.first P) hy)
    (by rw [Raw.rank_place hc hx,Raw.rank_place hc hy]; exact h)
  obtain ⟨ha,hb⟩ := tilt_rank (Raw.column_lt hj)
  obtain ⟨hs,he⟩ := Raw.time_spec hj
  have ht : tilt P (Raw.column P j) = Raw.time P j :=
    Grid.rank_inj _ ha hs (hb.trans he.symm)
  rw [point_place hc hx,point_place hc hy,←ht] at h'
  exact h'

theorem bracket_gap (hc : Rank.Projection.Clean P) (hj : Raw.valid P j)
    (ht : label P (x,y) = Raw.column P j)
    (hw : 0 < W (label P (x,y)))
    (ha : a ∈ P) (hb : b ∈ P)
    (hl : ε * row P (label P (x,y)) a < ε * row P (label P (x,y)) x)
    (hr : ε * row P (label P (x,y)) x + 2 * (W (label P (x,y)) * reach x y) <
      ε * row P (label P (x,y)) b)
    (h₁ : |slot P (label P (x,y)) a - slot P (label P (x,y)) x| ≤ M)
    (h₂ : |slot P (label P (x,y)) b - slot P (label P (x,y)) x| ≤ M) :
    Gap P W (2*M+1) ε (x,y) := by
  refine ⟨hw,?_⟩
  rw [ht] at hl hr h₁ h₂ ⊢
  let t := Raw.column P j
  let R := Finset.Icc (slot P t x - (M:ℤ)) (slot P t x + M)
  have hR : R.card = 2*M+1 := by unfold R; rw [Int.card_Icc];omega
  rw [←hR]
  apply card_le_card_of_injOn (slot P t)
  · intro z hz
    obtain ⟨hz,hlo,hhi⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁
    obtain ⟨h₂,h₂'⟩ := abs_le.mp h₂
    have hm := lt_of_lt_of_le hl hlo
    have hp := lt_of_le_of_lt hhi hr
    apply mem_Icc.mpr
    dsimp [t]
    by_cases hε' : 0 < ε
    · have h₃ : slot P (Raw.column P j) a < slot P (Raw.column P j) z := by
        by_contra! hn
        exact hm.not_ge (mul_le_mul_of_nonneg_left (slot_order hc hj hz ha hn) hε'.le)
      have h₄ : slot P (Raw.column P j) z < slot P (Raw.column P j) b := by
        by_contra! hn
        exact hp.not_ge (mul_le_mul_of_nonneg_left (slot_order hc hj hb hz hn) hε'.le)
      omega
    · have he := le_of_not_gt hε'
      have h₃ : slot P (Raw.column P j) z < slot P (Raw.column P j) a := by
        by_contra! hn
        exact hm.not_ge (mul_le_mul_of_nonpos_left (slot_order hc hj ha hz hn) he)
      have h₄ : slot P (Raw.column P j) b < slot P (Raw.column P j) z := by
        by_contra! hn
        exact hp.not_ge (mul_le_mul_of_nonpos_left (slot_order hc hj hz hb hn) he)
      omega
  exact fun _ hi _ hk hh => hc.place_inj _ (mem_filter.mp hi).1 (mem_filter.mp hk).1 hh

def change (P : Finset ℂ) (x y w : ℂ) :=
  tilt P (tick P w y) - tilt P (label P (x,y))

theorem at_contact (hc : Rank.Projection.Clean P) (he : (x,y) ∈ P.offDiag)
    (hu : (u,y) ∈ P.offDiag) :
    row P (label P (x,y)) u - row P (label P (x,y)) x = change P x y u * (u.re - y.re) := by
  have h := row_label hc he rfl
  have h' := row_label hc hu rfl
  unfold change
  simp only [row,level,label] at h h' ⊢
  linarith only [h,h']

theorem at_witness (hc : Rank.Projection.Clean P) (he : (x,y) ∈ P.offDiag)
    (hu : u ∈ P) (hxu : x ≠ u) (huy : u ≠ y) :
    |tilt P (label P (x,y)) - tilt P (tick P x u)| * reach x u =
      |change P x y u| * reach u y := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp he
  have hu' : (u,y) ∈ P.offDiag := mem_offDiag.mpr ⟨hu,hy,huy⟩
  have h := congrArg abs (at_contact hc he hu')
  rw [row_sub,abs_level_eq (hc.re_ne hx hu hxu),abs_mul] at h
  have h₁ : Wiring.Edge P (tick P x u) x u := ⟨hx,hu,hxu,rfl⟩
  rw [abs_sub_comm,h₁.tilt_eq]
  simpa only [reach,Complex.sub_re,abs_sub_comm u.re y.re] using h

structure Contacts (P : Finset ℂ) (W : ℕ → ℝ) (M : ℕ) (θ τ : ℝ)
    (x y u a b : ℂ) : Prop where
  sign : |θ| = 1
  sense : |τ| = 1
  pair : (x,y) ∈ P.offDiag
  near_pair : (u,y) ∈ P.offDiag
  left_pair : (a,y) ∈ P.offDiag
  right_pair : (b,y) ∈ P.offDiag
  distinct : x ≠ u
  width : 0 < W (label P (x,y))
  short : reach x u ≤ reach x y
  near_side : reach u y ≤ 2 * reach x y
  near_change : |change P x y u| ≤ 4 * W (label P (x,y))
  left_change : θ * change P x y a < 0
  right_change : 4 * W (label P (x,y)) ≤ θ * change P x y b
  left_side : 0 < τ * (a.re - y.re)
  right_side : reach x y < 2 * (τ * (b.re - y.re))
  left_rank : |slot P (label P (x,y)) a - slot P (label P (x,y)) x| ≤ M
  right_rank : |slot P (label P (x,y)) b - slot P (label P (x,y)) x| ≤ M

theorem Contacts.gap (h : Contacts P W M θ τ x y u a b)
    (hc : Rank.Projection.Clean P) (hj : Raw.valid P j)
    (ht : label P (x,y) = Raw.column P j) :
    Gap P W (2*M+1) (θ*τ) (x,y) := by
  refine bracket_gap hc hj ht h.width (mem_offDiag.mp h.left_pair).1
    (mem_offDiag.mp h.right_pair).1 ?_ ?_ h.left_rank h.right_rank
  · have h₁ := at_contact hc h.pair h.left_pair
    have h₂ := mul_neg_of_neg_of_pos h.left_change h.left_side
    rw [←sub_neg,←mul_sub,h₁]
    convert h₂ using 1
    ring
  · have h₁ := at_contact hc h.pair h.right_pair
    have h₂ : 0 ≤ τ * (b.re - y.re) := by
      have h₃ : 0 ≤ reach x y := abs_nonneg _
      linarith only [h₃,h.right_side]
    rw [add_comm,←lt_sub_iff_add_lt,←mul_sub,h₁]
    calc
      _ < 2 * (W (label P (x,y)) * (2 * (τ * (b.re - y.re)))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h.right_side h.width) (by norm_num)
      _ = 4 * W (label P (x,y)) * (τ * (b.re - y.re)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.right_change h₂
      _ = _ := by ring

theorem Contacts.drift (h : Contacts P W M θ τ x y u a b)
    (hc : Rank.Projection.Clean P) (hA : 8 ≤ A)
    (hl : Λ * reach x y ≤ length P (x,u) y * reach x u) :
    Drift P A Λ W (x,y) := by
  obtain ⟨hu,_,huy⟩ := mem_offDiag.mp h.near_pair
  refine ⟨u,hu,h.distinct,h.short,?_,hl⟩
  rw [at_witness hc h.pair hu h.distinct huy]
  calc
    _ ≤ 4 * W (label P (x,y)) * (2 * reach x y) :=
      mul_le_mul h.near_change h.near_side (abs_nonneg _)
        (mul_nonneg (by norm_num) h.width.le)
    _ = 8 * W (label P (x,y)) * reach x y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA h.width.le) (abs_nonneg _)

theorem Contacts.mem (h : Contacts P W M θ τ x y u a b)
    (hc : Rank.Projection.Clean P) (hj : Raw.valid P j)
    (ht : label P (x,y) = Raw.column P j) (hA : 8 ≤ A) {L : ℕ}
    (hs : TwoSided P A L (x,y))
    (hl : Λ * reach x y ≤ length P (x,u) y * reach x u) :
    (x,y) ∈ steps P L (2*M+1) A Λ (θ*τ) W :=
  mem_filter.mpr ⟨h.pair,hs,h.gap hc hj ht,h.drift hc hA hl⟩

end Directions.BandGap.Lift.Angles.OneSide
