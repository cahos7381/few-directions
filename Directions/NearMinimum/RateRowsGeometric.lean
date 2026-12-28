module

public import Directions.NearMinimum.RateRowsTest

/-!
# From the group costs back to the original line directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

open Board Rates
variable {K : ℕ}

theorem flat_test (hd : 0<d) (hn : gapThreshold (d+1)<P.card)
    (hc : K+4≤(d+1)*P.card) (hs : 2≤d ∨ K+13≤2*P.card) :
    exactCost P (d*P.card) K ↔ K=d*(lines P).card ∧
      ∃ (F : PlaneMap) (hu : ∀ x ∈ P.image F, ‖x‖=1),
        d≤choices (symmetries (points (Duo.circle hu))).card := by
  rw [flat_iff hd hn hc,card_lines]
  have ht (F : PlaneMap) (hu : ∀ x ∈ P.image F, ‖x‖=1) :
      Table (points (Duo.circle hu)) d K ↔
        d≤choices (symmetries (points (Duo.circle hu))).card ∧ K=d*(codes P).card := by
    have he := card_image_of_injective P F.injective
    have h₁ := (max_lt_iff.mp hn).2
    have hp : (points (Duo.circle hu)).Nonempty :=
      card_pos.mp (by rw [points_size,he];omega)
    have hq : ∀ x ∈ coords (points (Duo.circle hu)), ‖x‖=1 := by rwa [circle_coords]
    have hc' := valid_count hd (by omega : 40<P.card) hc hs
    rw [table_test hp hq hd (by rwa [points_size,he]),circle_coords,card_codes_affine]
  constructor
  · rintro ⟨F,hu,hT⟩
    obtain ⟨hg,hK⟩ := (ht F hu).mp hT
    exact ⟨hK,F,hu,hg⟩
  rintro ⟨hK,F,hu,hg⟩
  exact ⟨F,hu,(ht F hu).mpr ⟨hg,hK⟩⟩

theorem flat_price (cfg : Config P I T) (hd : 0<d) (hn : gapThreshold (d+1)<P.card)
    (hr : I.card=d*P.card) (hc : (data P I T).card+4≤(d+1)*P.card)
    (hs : 2≤d ∨ (data P I T).card+13≤2*P.card) :
    (data P I T).card=d*(lines P).card :=
  ((flat_test hd hn hc hs).mp ⟨I,T,cfg,hr,rfl⟩).1

def regularCost (n d K : ℕ) :=
  ∃ m g, n≤m ∧ K=d*m ∧ 3≤g ∧ g∣n ∧ g∣m ∧ d≤choices g

def exceptionalCost (n d K : ℕ) := d=1 ∧ 4∣n ∧ K+6=2*n

theorem flat_arithmetic (hd : 0<d) (hn : gapThreshold (d+1)<P.card)
    (hc : K+4≤(d+1)*P.card) (he : exactCost P (d*P.card) K) :
    regularCost P.card d K ∨ exceptionalCost P.card d K := by
  obtain ⟨F,hu,ht⟩ := (flat_iff hd hn hc).mp he
  let X := points (Duo.circle hu)
  have h₁ := (max_lt_iff.mp hn).2
  have hX : X.card=P.card := (points_size _).trans (card_image_of_injective _ F.injective)
  have hp : X.Nonempty := card_pos.mp (by omega)
  have hq : ∀ x∈coords X, ‖x‖=1 := by rwa [show X=points (Duo.circle hu) from rfl,circle_coords]
  have hg := (table_count hp hd ht).1
  obtain ⟨hm,hg₁,hg₂⟩ := divides_sizes hp hq hg
  have hb : X.card ≤ K := by
    by_contra! h
    have hs : K<d*(2*X.card-12) :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hd)
    have ha := (table_test hp hq hd hs).mp ht
    have := Nat.le_mul_of_pos_left (codes (coords X)).card hd
    omega
  rw [←hX] at hc ⊢
  rcases precise hp hq hd (by omega) hc ht with h|⟨rfl,h|h⟩
  · exact Or.inl ⟨_,_,hm,h.1,hg,hg₁,hg₂,h.2⟩
  · exact Or.inl ⟨K,3,hb,(one_mul _).symm,by decide,h.1,h.2.1,by decide⟩
  by_cases he : 4∣K
  · exact Or.inl ⟨K,4,hb,(one_mul _).symm,by decide,h.1,he,by decide⟩
  right
  have hh := h.2.1
  rw [Nat.even_iff] at hh
  exact ⟨rfl,h.1,by omega⟩

end CompleteViews

end Directions
