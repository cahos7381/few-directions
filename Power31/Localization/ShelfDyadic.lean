/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfOrder

/-!
# A dyadic decomposition in two orders
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool}


/-- At some dyadic resolution the two box indices differ by one or two. -/
theorem witness_scale (hle : i < j) (hm : j-i ≤ M) :
    ∃ a < Angles.depth M, i/2^a < j/2^a ∧ j/2^a ≤ i/2^a+2 := by
  let a := Nat.log 2 (j-i)
  have hp : 0 < 2^a := by positivity
  have h₁ : 2^a ≤ j-i := Nat.pow_log_le_self _ (by omega)
  have h₂ : j-i < 2^a*2 := by
    rw [←pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hi := Nat.div_add_mod i (2^a)
  have hi' := Nat.mod_lt i hp
  refine ⟨a,Nat.lt_succ_of_le (Nat.log_mono_right hm),?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.succ_mul,mul_comm (i/2^a)]
    omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.succ_mul,add_mul,mul_comm (i/2^a)]
  omega

def bin (P : Finset ℂ) (i a : ℕ) (x : ℂ) :=
  (place P i x).toNat/2^a

theorem bin_lt (h : bin P i a x < bin P i a y) :
    place P i x < place P i y := by
  by_contra! hn
  exact h.not_ge (Nat.div_le_div_right (Int.toNat_le_toNat hn))

theorem bin_scale (hc : Rank.Projection.Clean P) (hx : x ∈ P)
    (h : place P i x < place P i y) (hm : place P i y - place P i x ≤ ↑M) :
    ∃ a < Angles.depth M, bin P i a x < bin P i a y ∧ bin P i a y ≤ bin P i a x+2 := by
  have hx' := (SpanCount.slot_range hc i hx).1
  apply witness_scale (M:=M) (i:=(place P i x).toNat) (j:=(place P i y).toNat) <;> omega

def index (P : Finset ℂ) (i j : ℕ) (r : ℕ × ℕ) (x : ℂ) :=
  (bin P i r.1 x,bin P j r.2 x)

def cell (P : Finset ℂ) (i j : ℕ) (r c : ℕ × ℕ) :=
  P.filter fun x => index P i j r x = c

theorem cell_self (hx : x ∈ P) (i j : ℕ) (r : ℕ × ℕ) :
    x ∈ cell P i j r (index P i j r x) :=
  mem_filter.mpr ⟨hx,rfl⟩

theorem cell_separation (hc : Rank.Projection.Clean P) (hi : i ≤ t) (hj : t ≤ j)
    {r c d : ℕ × ℕ} (h₁ : c.1 < d.1) (h₂ : c.2 < d.2)
    (hx : x ∈ cell P i j r c) (hy : y ∈ cell P i j r d) :
    place P t x < place P t y := by
  obtain ⟨hx₀,rfl⟩ := mem_filter.mp hx
  obtain ⟨hy₀,rfl⟩ := mem_filter.mp hy
  exact through hc hx₀ hy₀ hi hj (bin_lt h₁) (bin_lt h₂)

theorem outermost_pair (hc : Rank.Projection.Clean P) (hu : U ⊆ P) (hv : V ⊆ P)
    (hx : x ∈ U) (hy : y ∈ V)
    (h : ∀ u ∈ U, ∀ v ∈ V, place P t u < place P t v)
    (hd : place P t y - place P t x ≤ ↑L) :
    x ∈ outermost P U L t true ∧ y ∈ outermost P V L t false := by
  have hbound : (Ico (place P t x) (place P t y)).card ≤ L := by
    rw [Int.card_Ico];omega
  constructor
  · refine mem_filter.mpr ⟨hx,le_trans ?_ hbound⟩
    apply card_le_card_of_injOn (place P t) _ ((SpanCount.order_inj hc _).mono
      (coe_subset.mpr ((filter_subset ..).trans hu)))
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_Ico.mpr ⟨le_of_lt he,h z hz y hy⟩
  refine mem_filter.mpr ⟨hy,le_trans ?_ hbound⟩
  apply card_le_card_of_injOn (place P t) _ ((SpanCount.order_inj hc _).mono
    (coe_subset.mpr ((filter_subset ..).trans hv)))
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact mem_Ico.mpr ⟨(h x hx z hz).le,neg_lt_neg_iff.mp he⟩

def vicinity (c : ℕ × ℕ) :=
  Icc (c.1-2) (c.1+2) ×ˢ Icc (c.2-2) (c.2+2)

theorem vicinity_size (c : ℕ × ℕ) : (vicinity c).card ≤ 25 := by
  rw [vicinity,card_product,Nat.card_Icc,Nat.card_Icc]
  exact Nat.mul_le_mul (show c.1+2+1-(c.1-2) ≤ 5 by omega)
    (show c.2+2+1-(c.2-2) ≤ 5 by omega)

/-- The two endpoints can pick their partners independently. -/
def choices (P : Finset ℂ) (i j L : ℕ) (x : ℂ) (r : ℕ × ℕ) :=
  let c := index P i j r x
  let U := cell P i j r c
  (vicinity c).biUnion fun d =>
    let V := cell P i j r d
    outermost P V (2*L) (first P U L true x) false ∪
      outermost P V (2*L) (first P U L false x) true

theorem choices_size (hc : Rank.Projection.Clean P) (i j L : ℕ) (x : ℂ) (r : ℕ × ℕ) :
    (choices P i j L x r).card ≤ 25*((2*L+1)+(2*L+1)) := by
  apply card_biUnion_le.trans
  refine (sum_le_card_nsmul _ _ ((2*L+1)+(2*L+1)) fun d _ => ?_).trans ?_
  · exact (card_union_le ..).trans (Nat.add_le_add
      (outermost_size hc (filter_subset ..)) (outermost_size hc (filter_subset ..)))
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (vicinity_size _)

end Directions.BandGap.Lift.Shelves
