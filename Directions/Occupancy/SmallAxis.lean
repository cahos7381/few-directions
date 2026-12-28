module

public import Directions.Occupancy.GridPack
public import Directions.Occupancy.FullOverlap

/-!
# A small set of output shifts by the Plünnecke–Petridis inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open scoped Pointwise

@[to_additive small_sum_axis]
theorem small_axis {G : Type*} [CommGroup G] [DecidableEq G] {A : Finset G}
    {k : ℕ} (ha : A.Nonempty) (hk : (A*A).card^2 ≤ k * A.card^2) :
    ∃ B ⊆ A, B.Nonempty ∧ (B*(A*A)).card ≤ k*B.card := by
  let F := A.powerset.erase ∅
  have hF : ∀ B : Finset G, B ∈ F ↔ B.Nonempty ∧ B ⊆ A := by
    intro B
    rw [show F = A.powerset.erase ∅ from rfl,mem_erase,mem_powerset,ne_empty_iff_nonempty]
  have hA := (hF A).mpr ⟨ha,Subset.refl _⟩
  obtain ⟨B,hb,hm⟩ := exists_min_image F (fun B => ((B*A).card:ℚ)/B.card) ⟨A,hA⟩
  obtain ⟨hp,hs⟩ := (hF B).mp hb
  have hmin (C : Finset G) (h : C ⊆ A) : (B*A).card*C.card ≤ (C*A).card*B.card := by
    rcases C.eq_empty_or_nonempty with rfl|hc
    · simp
    have he := hm C ((hF C).mpr ⟨hc,h⟩)
    have h₁ : (0:ℚ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hp)
    have h₂ : (0:ℚ) < C.card := Nat.cast_pos.mpr (card_pos.mpr hc)
    exact_mod_cast (div_le_div_iff₀ h₁ h₂).mp he
  have he := pluennecke_petridis_inequality_mul A (A := B) (B := A)
    (fun _ h => hmin _ (h.trans hs))
  rw [mul_comm A B,mul_assoc,←pow_two (B*A).card] at he
  refine ⟨B,hs,hp,?_⟩
  have hp' := card_pos.mpr hp
  have hq := card_pos.mpr ha
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B.card*A.card^2 by positivity)
  calc
    _ = (B*(A*A)).card * B.card * A.card^2 := by ring
    _ ≤ (B*A).card^2 * A.card^2 := Nat.mul_le_mul_right _ he
    _ = ((B*A).card*A.card)^2 := by ring
    _ ≤ ((A*A).card*B.card)^2 := Nat.pow_le_pow_left (hmin A (Subset.refl A)) _
    _ = (A*A).card^2 * B.card^2 := mul_pow ..
    _ ≤ k*A.card^2*B.card^2 := Nat.mul_le_mul_right _ hk
    _ = _ := by ring


open Grid

variable {ι : Type*} {U V : Finset ℝ} {I : Finset ι} {R : ι → Pt → Prop}
  {a b r s L K e k : ℕ}

structure Family (I : Finset ι) (R : ι → Pt → Prop) (U V : Finset ℝ) (r : ℕ) : Prop where
  hits : ∀ i ∈ I, Hits (R i) U V r
  curve : ∀ i ∈ I, ∀ S : Finset Pt, (∀ p ∈ S, R i p) → Curve S Prod.fst Prod.snd
  pair : TwoPerPair R I

theorem Family.exclude (h : Family I R U V r) (hi : I.card = a*b) (ha : 0 < a) (hb : 0 < b)
    (hx : 1000*U.card ≤ e*a) (hy : V.card ≤ k*b)
    (hl : 0 < L) (hk : 0 < K) (hs : U.card/L+3+(V.card/K+1)*2+s ≤ r)
    (ht : e*k*L*K < 1000*s) : False := by
  have he := graphs hl hk h.hits h.curve hs h.pair
  rw [hi] at he
  apply not_le.mpr ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a*b*2 by positivity)
  calc
    _ = 1000*(a*b*s*2) := by ring
    _ ≤ 1000*(U.card*V.card*(L*K)*2) := Nat.mul_le_mul_left _ he
    _ = (1000*U.card)*V.card*(L*K)*2 := by ring
    _ ≤ (e*a)*(k*b)*(L*K)*2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy))
    _ = _ := by ring

theorem Family.low (h : Family I R U V r) (hi : I.card = a*b)
    (ha : 55000 ≤ a) (hb : 0 < b) (hb' : b ≤ a)
    (hx : 1000*U.card ≤ 1700*a) (hy : V.card ≤ 3*b)
    (hr : 320*a ≤ 1000*(r+10)) : False :=
  h.exclude hi (by omega) hb hx hy (by decide : 0 < 16) (by decide : 0 < 56)
    (s := 4570) (by omega) (by decide)

theorem Family.mid (h : Family I R U V r) (hi : I.card = a*b)
    (ha : 55000 ≤ a) (hb : 0 < b) (hb' : b ≤ a)
    (hx : 1000*U.card ≤ 2000*a) (hy : V.card ≤ 4*b)
    (hr : 520*a ≤ 1000*(r+10)) : False :=
  h.exclude hi (by omega) hb hx hy (by decide : 0 < 12) (by decide : 0 < 45)
    (s := 4321) (by omega) (by decide)

theorem Family.high (h : Family I R U V r) (hi : I.card = a*b)
    (ha : 55000 ≤ a) (hb : 0 < b) (hb' : b ≤ a)
    (hx : 1000*U.card ≤ 2174*a) (hy : V.card ≤ 11*b)
    (hr : 826*a ≤ 1000*(r+10)) : False :=
  h.exclude hi (by omega) hb hx hy (by decide : 0 < 8) (by decide : 0 < 79)
    (s := 15114) (by omega) (by decide)

end Strips

end Directions
