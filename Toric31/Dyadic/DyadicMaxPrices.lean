/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicMaxTables

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer.Dyadic

open Levels RealModel
open scoped Topology

variable {d n s k : ℕ} {V : Finset (ℝ × ℝ)}

def prices (d s k : ℕ) (b : Bool) : Set ℕ :=
  {e | ∃ V, Eligible d s V ∧ Cartesian.leastExcess V k b=e}

def rationalPrices (d s k : ℕ) (b : Bool) : Set ℕ :=
  {e | ∃ V, Eligible d s V ∧ rationalLeast V k b=e}

theorem rationalPrices_eq (d s k : ℕ) (b : Bool) :
    rationalPrices d s k b = prices d s k b := by
  ext e
  constructor
  · rintro ⟨V,h,rfl⟩
    exact ⟨V,h,(h.1.least_eq k b).symm⟩
  rintro ⟨V,h,rfl⟩
  exact ⟨V,h,h.1.least_eq k b⟩

theorem prices_sub (d s k : ℕ) (b : Bool) :
    prices d s k b ⊆ Free.possibleReal d s k b := by
  rintro e ⟨V,⟨_,hc,hh,hr⟩,rfl⟩
  exact ⟨V,hr,hc,hh,rfl⟩

theorem prices_complex (d s k : ℕ) (b : Bool) :
    prices d s k b ⊆ Free.possible d s k b :=
  (prices_sub d s k b).trans (Free.possibleReal_sub d s k b)

/-- Also handles the empty marked baseline class at sizes zero and one,
with the convention that its natural infimum is zero. -/
theorem prices_bdd (d s k : ℕ) (b : Bool) : BddAbove (prices d s k b) := by
  refine ⟨(k+(s+1))*(k+(s+1)),?_⟩
  intro e he
  obtain ⟨T,ht,hc,_,rfl⟩ := prices_complex d s k b he
  change sInf (attainable T k b) ≤ _
  by_cases h : (attainable T k b).Nonempty
  · obtain ⟨_,A,hA,rfl⟩ := h
    refine (Nat.sInf_le (s:=attainable T k b) ⟨A,hA,rfl⟩).trans ?_
    have ha := hA.1
    have hu : (directions (scene A T)).card ≤ (scene A T).offDiag.card := card_image_le
    rw [offDiag_card,scene_card A ht,ha,hc] at hu
    rw [excess,ha]
    omega
  rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty]
  exact Nat.zero_le _

/-- The entire generic finite-size price, with either marking convention,
occurs already in the integral grid subclass. -/
theorem Plan.mem_prices (P : Plan d n) (hn : 1≤n) {x : Fin (d+1) → ℂ}
    (hx : AlgebraicIndependent ℚ x) (k : ℕ) (b : Bool) :
    Fibres.leastExcess (P.points x) k b ∈ prices d (n+1) k b := by
  obtain ⟨V,hV,he⟩ := P.each_size hn k
  exact ⟨V,hV,(hV.1.least_eq _ _).symm.trans (congrArg sInf (he x hx k le_rfl b))⟩

theorem maximum (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (k : ℕ) (b : Bool) :
    ∃ V, Eligible d s V ∧ Cartesian.leastExcess V k b = sSup (prices d s k b) := by
  obtain ⟨V,hV,_⟩ := moving_real hd hs hh
  exact Nat.sSup_mem (s:=prices d s k b) ⟨_,V k,hV k,rfl⟩ (prices_bdd d s k b)

theorem maximum_rational (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (hk : 2≤k) (b : Bool) :
    ∃ V, Eligible d s V ∧ rationalLeast V k b=sSup (rationalPrices d s k b) ∧
      Cartesian.leastExcess V k b=sSup (prices d s k b) ∧
      ∃ A : Finset ℚ, A.card=k ∧ (b=true → 0∈A ∧ 1∈A) ∧
        Cartesian.excess (A.image ((↑) : ℚ → ℝ)) V=sSup (prices d s k b) := by
  obtain ⟨V,hV,he⟩ := maximum hd hs hh k b
  obtain ⟨A,ha,hm,hx⟩ := hV.1.minimum hk b
  exact ⟨V,hV,by rw [rationalPrices_eq,hV.1.least_eq,he],he,A,ha,hm,hx.trans he⟩

end Directions.Critical.ComplexGap.Transfer.Dyadic
