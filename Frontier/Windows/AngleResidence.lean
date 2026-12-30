/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePower

/-!
# Residence time of a triple in a rank interval
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {a' : ℝ}

/-- The radius is measured in ranks before a whole physical column. -/
def Seen (P : Finset ℂ) (A j : ℕ) (α : ℝ) (e : ℂ × ℂ) :=
  |place P j e.2 - place P j e.1| ≤ (A : ℤ) ∧
  |place P j (Rich.combine (1-α) α e) - place P j e.1| ≤ (A : ℤ)

def visits (P : Finset ℂ) (A : ℕ) (α : ℝ) (e : ℂ × ℂ) :=
  ((range (lines P).card).filter fun j => Seen P A j α e).card

def band (P : Finset ℂ) (A j b : ℕ) :=
  P.filter fun z => place P j z ∈ Icc (↑(b*A) - ↑A : ℤ) (↑(b*A+A) + ↑A-1)

theorem band_size (hc : Rank.Projection.Clean P) (A j b : ℕ) :
    (band P A j b).card ≤ 3*A := by
  let T := Icc (↑(b*A) - ↑A : ℤ) (↑(b*A+A) + ↑A-1)
  apply le_trans (b:=T.card)
  · exact card_le_card_of_injOn (place P j) (fun _ h => (mem_filter.mp h).2)
      ((SpanCount.order_inj hc _).mono (fun _ h => (mem_filter.mp h).1))
  unfold T
  rw [Int.card_Icc]
  omega

theorem band_triple (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : e ∈ Rich.triples P a') (hh : Seen P S j a' e) :
    ∃ b ∈ bins P.card S, e ∈ Rich.triples (band P S j b) a' := by
  obtain ⟨he,hu⟩ := mem_filter.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp he
  obtain ⟨hn,hb⟩ := SpanCount.slot_range hc j hx
  let b := (place P j e.1).toNat/S
  have hm : b ∈ bins P.card S :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Int.toNat_le.mpr hb.le)))
  have ht := (block_iff hs).mp (show (place P j e.1).toNat/S = b from rfl)
  rw [add_mul,one_mul] at ht
  have h (z) (hz : z ∈ P) (hh : |place P j z-place P j e.1| ≤ (S:ℤ)) :
      z ∈ band P S j b := by
    obtain ⟨_,_⟩ := abs_le.mp hh
    exact mem_filter.mpr ⟨hz,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  exact ⟨b,hm,mem_filter.mpr ⟨mem_product.mpr ⟨h _ hx (by simp),h _ hy hh.1⟩,h _ hu hh.2⟩⟩

def triplePower (q : ℕ) := Rich.power ((9*q)^2)

theorem tiny_band (ha : a' ≠ 0) (hb : a' ≠ 1) (hl : LineBound P B)
    (hn : q*(B+1)^triplePower q < S) (hs : P.card ≤ 3*S) :
    q*(Rich.triples P a').card < S^2 := by
  by_contra! he
  have h₀ : (Rich.triples P a').card ≤ P.card^2 :=
    (card_le_card (filter_subset ..)).trans_eq (by rw [card_product,sq])
  have hj : S ≤ q*P.card := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow]
    exact he.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) h₀)
  have hh : (B+1)^triplePower q < P.card :=
    lt_of_not_ge (fun h => hn.not_ge (hj.trans (Nat.mul_le_mul_left q h)))
  have h' := Rich.sparse_triples ha hb hl hh
  have hm := Nat.pow_le_pow_left hs 2
  rw [mul_pow] at hm
  linarith only [h',hm,he]

theorem seen_count (hc : Rank.Projection.Clean P) (ha : a' ≠ 0) (hb : a' ≠ 1)
    (hl : LineBound P B) (hn : q*(B+1)^triplePower q < S) (hs : S ≤ P.card) (j : ℕ) :
    q*((Rich.triples P a').filter (Seen P S j a')).card ≤ 2*P.card*S := by
  have hp : 0 < S := by omega
  let V := fun b => Rich.triples (band P S j b) a'
  have hsub : (Rich.triples P a').filter (Seen P S j a') ⊆ (bins P.card S).biUnion V := by
    intro e he
    obtain ⟨he,hh⟩ := mem_filter.mp he
    exact mem_biUnion.mpr (band_triple hc hp he hh)
  calc
    _ ≤ q * ∑ b ∈ bins P.card S, (V b).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _b ∈ bins P.card S, S^2 := by
      rw [mul_sum]
      exact sum_le_sum fun b _ => (tiny_band ha hb (hl.mono (filter_subset ..)) hn
        (band_size hc S j b)).le
    _ = (bins P.card S).card*S*S := by rw [sum_const,smul_eq_mul,sq,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (bins_size (D:=1) (by rw [one_mul]) hs)

theorem visits_count (hc : Rank.Projection.Clean P) (ha : a' ≠ 0) (hb : a' ≠ 1)
    (hl : LineBound P B) (hd : (lines P).card ≤ D*P.card)
    (hn : q*(B+1)^triplePower q < S) (hs : S ≤ P.card) :
    q * ∑ e ∈ Rich.triples P a', visits P S a' e ≤ 2*D*P.card^2*S := by
  have h : ∑ e ∈ Rich.triples P a', visits P S a' e =
      ∑ j ∈ range (lines P).card, ((Rich.triples P a').filter (Seen P S j a')).card := by
    unfold visits
    simp only [card_filter]
    rw [sum_comm]
  rw [h,mul_sum]
  apply le_trans (sum_le_sum (fun j _ => seen_count hc ha hb hl hn hs j))
  rw [sum_const,smul_eq_mul,card_range]
  exact (Nat.mul_le_mul_right _ hd).trans_eq (by ring)

end Directions.BandGap.Lift.Angles
