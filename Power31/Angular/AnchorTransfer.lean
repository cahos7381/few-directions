/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.AnchorWeight

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

def moveCost (l : ℕ) (H : ℝ) := 2*anchorCost l*(1+ratioCap l H)

theorem moveCost_pos (l : ℕ) {H : ℝ} (hH : 1 ≤ H) : 0 < moveCost l H := by
  have h₁ := anchorCost_pos l
  have h₂ := ratioCap_pos l hH
  unfold moveCost
  positivity

namespace Table

variable {T : Table} {a n l i j k k' : ℕ} {H : ℝ} {P Q : ℕ → Prop}

theorem inside_of_between (h : Monotone (T.f)) (hl : T.f a < T.f k) (hr : T.f k < T.f (a+n)) :
    k ∈ bar a n :=
  mem_bar.mpr ⟨(lt_of_not_ge fun he => hl.not_ge (h he)).le,
    lt_of_not_ge fun he => hr.not_ge (h he)⟩

theorem Pair.rect (h : T.Pair a n l H i j) (hz : T.zone l i k) :
    (T.v (T.y k) - T.v (T.x j)) * (T.f (T.across j k) - T.f i) =
      (T.v (T.y i) - T.v (T.x j)) * (T.f j - T.f i) +
      (T.v (T.y k) - T.v (T.x i)) * (T.f k - T.f i) :=
  T.across_rect h.column ((T.zone_iff ..).mp hz).1

theorem Pair.stays (h : T.Pair a n l H i j) (hz : T.zone l i k) :
    T.zone l j (T.across j k) := by
  obtain ⟨_,hx,hy⟩ := T.across_spec j k
  exact (T.zone_iff ..).mpr ⟨hx,by rw [hy,←h.column];exact ((T.zone_iff ..).mp hz).2⟩

theorem Pair.inj (h : T.Pair a n l H i j) (hk : k ∈ bar a n) (hk' : k' ∈ bar a n)
    (hz : T.zone l i k) (hz' : T.zone l i k') (he : T.across j k = T.across j k') : k = k' := by
  have hu := (T.across_spec j k).2.2
  rw [he,(T.across_spec j k').2.2] at hu
  exact T.unique (bar_sub h.sample.valid hk) (bar_sub h.sample.valid hk')
    (((T.zone_iff ..).mp hz).1.trans ((T.zone_iff ..).mp hz').1.symm) hu.symm

theorem hits_map (f : ℕ → ℕ)
    (hm : ∀ k ∈ bar a n, P k → f k ∈ bar a n ∧ Q (f k))
    (hi : ∀ k ∈ bar a n, ∀ k' ∈ bar a n, P k → P k' → f k = f k' → k = k') :
    hits P a n ≤ hits Q a n := by
  unfold hits
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn f
  · intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    exact mem_filter.mpr (hm k hk hp)
  intro k hk k' hk' he
  obtain ⟨hk,hp⟩ := mem_filter.mp hk
  obtain ⟨hk',hp'⟩ := mem_filter.mp hk'
  exact hi _ hk _ hk' hp hp' he

theorem Pair.count (h : T.Pair a n l H i j)
    (hm : ∀ k ∈ bar a n, T.zone l i k → P k →
      T.across j k ∈ bar a n ∧ Q (T.across j k)) :
    hits (fun k => P k ∧ T.zone l i k) a n ≤ hits (fun k => Q k ∧ T.zone l j k) a n := by
  apply hits_map (T.across j)
  · rintro k hk ⟨hp,hz⟩
    exact ⟨(hm k hk hz hp).1,(hm k hk hz hp).2,h.stays hz⟩
  rintro k hk k' hk' ⟨_,hz⟩ ⟨_,hz'⟩ he
  exact h.inj hk hk' hz hz' he

/-- One-sided comparison of any two convex rank events via the rectangle.
The constants are independent of the sizes of the anchor tests. -/
theorem Pair.transport (h : T.Pair a n l H i j) (hp : Slice P) (hq : Slice Q)
    (hm : ∀ k ∈ bar a n, T.zone l i k → P k →
      T.across j k ∈ bar a n ∧ Q (T.across j k)) :
    mass a n P ≤ T.ratio a n l i j * mass a n Q + moveCost l H * T.E a n := by
  have hu := h.count hm
  have h₁ := (abs_le.mp (hp.test a n (T.zone l i))).1
  have h₂ := (abs_le.mp (hq.test a n (T.zone l j))).2
  have he : mass a n P * T.volume a n l i ≤ mass a n Q * T.volume a n l j +
      2*anchorCost l*T.E a n*(T.volume a n l i + T.volume a n l j) := by
    have hh := h.error
    have hh' := h.swap.error
    unfold volume at *
    linarith only [hu,h₁,h₂,hh,hh']
  have hV := h.vol_pos
  have h' : mass a n P ≤ T.ratio a n l i j * mass a n Q +
      2*anchorCost l*(1+T.ratio a n l i j)*T.E a n := by
    unfold ratio
    field_simp
    linarith only [he]
  unfold moveCost
  refine h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.ratio_le)
      (mul_nonneg (by norm_num) (anchorCost_pos l).le)) (T.E_nonneg ..)))

end Table

end Directions.BandGap.Lift.Polar
