/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleLoad

/-!
# Initial rank distance of two particles meeting in the same block
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

theorem block_iff (hs : 0 < S) : t/S = k ↔ k*S ≤ t ∧ t < (k+1)*S := by
  rw [←Nat.le_div_iff_mul_le hs,←Nat.div_lt_iff_lt_mul hs]
  omega

theorem lower_bound (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hs : 0 < S) (hxy : x.re < y.re) (hk : tick P x y/S = k) :
    Wiring.lower P (k*S) y ⊆ Wiring.lower P (k*S) x ∪ (neighbors P S k x ∪ neighbors P S k y) := by
  have hij : k*S ≤ (k+1)*S := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h₁ := ((SpanCount.meets_iff hc hx hy hij).mp ⟨hxy,(block_iff hs).mp hk⟩).2
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  have hzy := (SpanCount.order hc hz hy).mpr hz'
  rcases lt_or_ge (place P (k*S) z) (place P (k*S) x) with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hz,(SpanCount.order hc hz hx).mp h⟩)
  apply mem_union_right
  rcases lt_or_ge (place P ((k+1)*S) z) (place P ((k+1)*S) x) with ht|ht
  · have hh := h.lt_of_ne fun he => ht.ne
      (congrArg _ (SpanCount.order_inj hc _ hx hz he).symm)
    have hm := SpanCount.link ((SpanCount.meets_iff hc hx hz hij).mpr ⟨hh,ht⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hz,hm.1,(block_iff hs).mpr hm.2⟩)
  have hm := (SpanCount.link ((SpanCount.meets_iff hc hz hy hij).mpr
    ⟨hzy,h₁.trans_le ht⟩)).symm
  exact mem_union_right _ (mem_filter.mpr ⟨hz,hm.1,(block_iff hs).mpr hm.2⟩)

theorem ordered_distance (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hs : 0 < S) (hxy : x.re < y.re) (hk : tick P x y/S = k)
    (h₁ : (neighbors P S k x).card ≤ C*S) (h₂ : (neighbors P S k y).card ≤ C*S) :
    |place P (k*S) y-place P (k*S) x| ≤ (↑(2*C*S) : ℤ) := by
  have h := (card_le_card (lower_bound hc hx hy hs hxy hk)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left
      ((card_union_le ..).trans (Nat.add_le_add h₁ h₂)) _))
  have hlt := (SpanCount.order hc hx hy).mpr (Or.inl ⟨hxy,((block_iff hs).mp hk).1⟩)
  rw [abs_of_pos (sub_pos.mpr hlt)]
  unfold place
  rw [mul_assoc]
  omega

theorem distance (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (h : e ∈ P.offDiag) (hk : tick P e.1 e.2/S = k)
    (h₁ : ¬Heavy P S C e) (h₂ : ¬Heavy P S C e.swap) :
    |place P (k*S) e.2-place P (k*S) e.1| ≤ (↑(2*C*S) : ℤ) := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h
  have hx' := not_heavy h₁ hx
  have hy' := not_heavy h₂ hy
  rw [hk] at hx'
  rw [Prod.fst_swap,Prod.snd_swap,tick_symm P e.2 e.1,hk] at hy'
  rcases lt_or_gt_of_ne (hc.re_ne hx hy hne) with ht|ht
  · exact ordered_distance hc hx hy hs ht hk hx' hy'
  rw [abs_sub_comm]
  exact ordered_distance hc hy hx hs ht (by rw [tick_symm,hk]) hy' hx'

end Directions.BandGap.Lift.Angles
