/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.PowerCases
public import Lift30.FanFloor

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Power

open Literal LinearBound Rank.Wild.Drawing

variable {P X : Finset ℂ} {D k : ℕ} {C : ℝ}

/-- A sharp large trace, together with its uniqueness test and line bound. -/
structure Trace (P X : Finset ℂ) (D : ℕ) : Prop where
  sub : X ⊆ P
  general : General X
  conic : OnConic X
  size : P.card ≤ X.card + (2*D-1)
  improved : 2 ≤ D → General P → P.card ≤ X.card + 2*(D-1)
  contains : ∀ Y ⊆ P, OnConic Y → 5 ≤ (Y ∩ X).card → Y ⊆ X

theorem Trace.overlap (e : Trace P X D) {Y : Finset ℂ} (h : Y ⊆ P) :
    Y.card ≤ (Y ∩ X).card + (2*D-1) := by
  have h₁ := card_le_card (union_subset h e.sub)
  have h₂ := card_inter_add_card_union Y X
  have h₃ := e.size
  omega

theorem Trace.lines (e : Trace P X D) (hd : 1 ≤ D) : LineBound P (2*D+1) := by
  intro Y hy hY
  have h₀ := LineBound.of_general e.general (Y ∩ X) inter_subset_right
    (hY.subset (coe_subset.mpr inter_subset_left))
  have h := e.overlap hy
  omega

theorem Trace.chief (e : Trace P X D) (hd : 1 ≤ D) : ArbitraryChief P D := by
  refine ⟨X,e.sub,e.general,e.conic,e.size,?_⟩
  intro Y hy hY hh
  have h := e.overlap hy
  exact e.contains Y hy hY (by omega)

theorem trace_of_normal {F : PlaneMap} {A : Finset ℂ} {f : ℂ → Prop}
    (hd : 1 ≤ D) (g : Principal (P.image F) A f D) : Trace P (A.image F.symm) D := by
  refine ⟨?_,g.gen.image_affine F.symm,g.conic.image_affine F.symm,?_,?_,?_⟩
  · simpa only [image_affine_symm] using image_mono F.symm g.sub
  · have hl := g.bound
    rw [card_image_of_injective _ F.injective] at hl
    rw [card_image_of_injective _ F.symm.injective]
    omega
  · intro hD hg
    have hl := Fraction.general_bound g (hg.image_affine F) hD
    rw [card_image_of_injective _ F.injective] at hl
    rwa [card_image_of_injective _ F.symm.injective]
  intro Y hy hY hcard
  have hh : 5 ≤ (Y.image F ∩ A).card := by
    have h := image_mono F (show Y ∩ A.image F.symm ⊆ A.image F.symm from inter_subset_right)
    have h₀ : (A.image F.symm).image F = A := by simp [image_image, Function.comp_def]
    rw [h₀] at h
    have he := card_le_card (subset_inter (image_mono F
      (show Y ∩ A.image F.symm ⊆ Y from inter_subset_left)) h)
    rw [card_image_of_injective _ F.injective] at he
    exact hcard.trans he
  have := image_mono F.symm (g.contains (image_mono F hy) (hY.image_affine F) hh)
  rwa [image_affine_symm] at this

def LongLine (P : Finset ℂ) (k : ℕ) : Prop :=
  ∃ X ⊆ P, Collinear ℝ (X : Set ℂ) ∧ P.card ≤ X.card ^ k

/-- This uses a bounded additive gap below the next integer coefficient.
In particular the exponent will be uniform throughout each half-open strip. -/
theorem gap (h : PowerChief (D+1)) (hd : 1 ≤ D) :
    ∃ k N : ℕ, 0 < k ∧ ∀ P : Finset ℂ, N ≤ P.card →
      (slopes P).card+30*D^2+1 < (D+1)*P.card+7*D →
        (∃ (F : PlaneMap) (f : ℂ → Prop) (A : Finset ℂ),
          Principal (P.image F) A f D) ∨ LongLine P k := by
  obtain ⟨k,N,hk,ht⟩ := h
  refine ⟨k,N+9000000*(D+1)^7,hk,?_⟩
  intro P hn hm
  rw [card_slopes] at hm
  have hD : D ≤ D^2 := Nat.le_self_pow (by decide) _
  exact (ht P (by omega) (by omega)).imp_left fun ha => ha.principal_gap hd (by omega) hm

theorem strip (h : PowerChief (D+1)) (hd : 1 ≤ D) :
    ∃ k : ℕ, 0 < k ∧ ∀ C : ℝ, C < D+1 →
      ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
        ((slopes P).card : ℝ) ≤ C*P.card →
        ((∃ X, Trace P X D) ∧ ¬LongLine P k) ∨ (LongLine P k ∧ ¬LineBound P (2*D+1)) := by
  obtain ⟨k,M,hk,hM⟩ := gap h hd
  refine ⟨k,hk,?_⟩
  intro C hc
  obtain ⟨T,hT⟩ := exists_nat_gt ((30*(D:ℝ)^2+1)/(D+1-C))
  refine ⟨M+T+(2*D+1)^k+1,?_⟩
  intro P hn hm
  have h₁ := (div_lt_iff₀ (show 0<(D:ℝ)+1-C by linarith)).mp
    (hT.trans_le (Nat.cast_le.mpr (show T ≤ P.card by omega)))
  have h₂ : (slopes P).card + 30*D^2+1 < (D+1)*P.card := by
    exact_mod_cast (show ((slopes P).card:ℝ)+30*(D:ℝ)^2+1 < (D+1)*P.card by linarith)
  have h₃ (hb : LineBound P (2*D+1)) (hl : LongLine P k) : False := by
    obtain ⟨X,hX,hx,hs⟩ := hl
    have := hs.trans (Nat.pow_le_pow_left (hb X hX hx) k)
    omega
  rcases hM P (by omega) (by omega) with ⟨F,f,A,g⟩ | hl
  · have he := trace_of_normal hd g
    exact Or.inl ⟨⟨_,he⟩,h₃ (he.lines hd)⟩
  exact Or.inr ⟨hl,fun hb => h₃ hb hl⟩

end Directions.BandGap.Lift.Power
