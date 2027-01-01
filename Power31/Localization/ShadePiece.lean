/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeSample

/-!
# Average simultaneous marking on two short rank segments
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


variable {r₁ r₂ : ℤ}

theorem seen_piece (hc : Rank.Projection.Clean P) (hf : Full P X) (hj : 0 < J)
    (hE : E ⊆ (segment P i r₁ J ∩ X) ×ˢ (segment P i r₂ J ∩ X)) :
    P.powerset.card*E.card ≤ P.powerset.card*(20102*J) +
      2^(2*J)*∑ Q ∈ P.powerset, (E ∩ seen Q X J).card := by
  let A := segment P i r₁ J ∪ segment P i r₂ J
  have ha : A ⊆ P := union_subset (filter_subset ..) (filter_subset ..)
  have hm : A.card ≤ 2*J :=
    (card_union_le ..).trans ((Nat.add_le_add (segment_size hc ..) (segment_size hc ..)).trans_eq
      (two_mul _).symm)
  have hb (Q) (hQ : Q ∈ P.powerset) :
      E.card ≤ 20102*J+(E ∩ seen (force A X Q) X J).card := by
    have hq := force_sub (X:=X) ha (mem_powerset.mp hQ)
    exact missing_bound hE
      ((card_le_card inter_subset_left).trans (segment_size hc ..))
      ((card_le_card inter_subset_left).trans (segment_size hc ..))
      (segment_ink hc hf hq hj (force_inter X Q subset_union_left))
      (segment_ink hc hf hq hj (force_inter X Q subset_union_right))
  have hh := sum_le_sum hb
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at hh
  exact hh.trans (Nat.add_le_add_left
    (force_bound X ha hm (fun Q => (E ∩ seen Q X J).card)) _)

def number (P : Finset ℂ) (i : ℕ) (r : ℤ) (J : ℕ) (x : ℂ) :=
  (place P i x-r).toNat/J

def labels (P : Finset ℂ) (i : ℕ) (r : ℤ) (J : ℕ) (e : ℂ × ℂ) :=
  (number P i r J e.1,number P i r J e.2)

def Within (P U : Finset ℂ) (i : ℕ) (r : ℤ) (m : ℕ) :=
  U ⊆ P ∧ ∀ x ∈ U, r ≤ place P i x ∧ place P i x < r+m

theorem Within.shrink (h : Within P U i r m) (hs : V ⊆ U) :
    Within P V i r m := ⟨hs.trans h.1, fun x hx => h.2 x (hs hx)⟩

theorem Within.locate (h : Within P U i r m) (hx : x ∈ U) (hj : 0 < J)
    (he : number P i r J x = a) :
    x ∈ segment P i (r+↑(a*J)) J := by
  have hh := (block_iff hj).mp he
  have hx' := h.2 x hx
  rw [add_mul,one_mul] at hh
  exact mem_filter.mpr ⟨h.1 hx,mem_Ico.mpr ⟨by omega,by omega⟩⟩

theorem Within.limit (h : Within P U i r m) (hx : x ∈ U) (J : ℕ) :
    number P i r J x ∈ bins m J := by
  have hx' := h.2 x hx
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))

theorem box_within (P : Finset ℂ) (S C k b : ℕ) :
    Within P (box P S C k b) (k*S) (↑(b*S) - ↑(2*C*S)) ((4*C+1)*S) := by
  refine ⟨filter_subset ..,?_⟩
  intro x hx
  obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hx).2
  refine ⟨ha,?_⟩
  rw [add_mul,one_mul,mul_assoc 2 C S,mul_assoc 4 C S]
  rw [mul_assoc] at hb
  omega

end Directions.BandGap.Lift.Shelves
