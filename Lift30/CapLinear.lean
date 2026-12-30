/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Linear
public import Lift30.CapSharp
public import Lift30.Incidence.CapSharpTwin

/-!
# The sharp exception count with bounded collinearity and an arbitrary-size conic
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift

open Literal

/-- No assumption of general position on the input. -/
theorem bounded_chief (D B : ℕ) (hd : 2 ≤ D) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ArbitraryChief P D :=
  recovery.bounded D B hd

theorem bounded_principal (D B : ℕ) (hd : 2 ≤ D) :
    ∃ N : ℕ, ∀ P : Finset ℂ,
      (∀ X ⊆ P, Collinear ℝ (X : Set ℂ) → X.card ≤ B) → N ≤ P.card →
      (slopes P).card ≤ D*P.card →
      ∃ X ⊆ P, NoThreeCollinear X ∧ QuadraticTrace X ∧
        P.card ≤ X.card+(2*D-1) ∧
        ∀ Y ⊆ P, OnConic Y → 2*D+3 < Y.card → Y ⊆ X := by
  obtain ⟨N,hN⟩ := bounded_chief D B hd
  refine ⟨N+2*D+5,?_⟩
  intro P hb hn hm
  rw [card_slopes] at hm
  obtain ⟨X,hX,hg,hc,hs,ht⟩ := hN P hb (by omega) hm
  exact ⟨X,hX,no_three_iff.mpr hg,quadratic_of_general hg (by omega) hc,hs,ht⟩

theorem bounded_sharp {D n B : ℕ} (hd : 2 ≤ D) (hn : 4*D+3 ≤ n) (hb : 3 ≤ B) :
    ∃ P : Finset ℂ, P.card = n ∧ LineBound P B ∧ (slopes P).card ≤ D*n ∧
      IsGreatest {a | ∃ A ⊆ P, OnConic A ∧ A.card=a} (n-(2*D-1)) := by
  obtain ⟨P,hp,hb',hm,⟨A,hA,he,ha⟩,hs⟩ := CapSharp.sharp hd hn
  refine ⟨P,hp,hb'.weaken hb,by rwa [card_slopes],⟨A,hA,he,by omega⟩,?_⟩
  rintro _ ⟨X,hX,hc,rfl⟩
  have := hs _ hX hc
  omega

theorem line_or_principal (D k : ℕ) (hd : 2 ≤ D) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ArbitraryChief P D ∨ ∃ X ⊆ P, X.card = k ∧ Collinear ℝ (X : Set ℂ) := by
  obtain ⟨N,hN⟩ := bounded_chief D k hd
  refine ⟨N,?_⟩
  intro P hn hm
  by_cases hb : LineBound P k
  · exact Or.inl (hN P hb hn hm)
  unfold LineBound at hb
  push Not at hb
  obtain ⟨A,hA,hc,ha⟩ := hb
  obtain ⟨X,hX,hx⟩ := exists_subset_card_eq ha.le
  exact Or.inr ⟨X,hX.trans hA,hx,hc.subset (coe_subset.mpr hX)⟩

theorem parallel_of_line {P : Finset ℂ} (h : Collinear ℝ (P : Set ℂ)) : ParallelPair P := by
  obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  by_cases hn : v = 0
  · refine ⟨1,0,p.re,p.re+1,Or.inl one_ne_zero,by linarith,?_⟩
    intro x hx
    obtain ⟨s,hs⟩ := hv x hx
    left
    simp [hs,hn]
  refine ⟨v.im,-v.re,v.im*p.re-v.re*p.im,v.im*p.re-v.re*p.im+1,?_,by linarith,?_⟩
  · by_contra! he
    exact hn (Complex.ext (by simpa using he.2) he.1)
  intro x hx
  obtain ⟨s,hs⟩ := hv _ hx
  change x = s • v + p at hs
  left
  rw [hs]
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

/-- Every prescribed number of points, with no restriction on collinearities.
The witness can be required either to be in general position or to lie on one line. -/
theorem elekes_any {C : ℝ} (hc : 0 < C) (k : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → ((slopes P).card : ℝ) ≤ C*P.card →
      ∃ X ⊆ P, X.card = k ∧
        (∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
          ∀ z ∈ X, a*z.re^2+b*z.re*z.im+c*z.im^2+d*z.re+e*z.im+f = 0) ∧
        (NoThreeCollinear X ∨ Collinear ℝ (X : Set ℂ)) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (C+2)
  have hd : 2 ≤ D := by exact_mod_cast (show (2:ℝ) ≤ D by linarith)
  obtain ⟨N,hN⟩ := line_or_principal D k hd
  refine ⟨N+2*D+k+5,?_⟩
  intro P hn hm
  rw [card_slopes] at hm
  have hm' : (lines P).card ≤ D*P.card := by
    exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right (show C ≤ D by linarith)
      (Nat.cast_nonneg P.card))
  rcases hN P (by omega) hm' with ⟨A,hA,hg,he,ha,_⟩|⟨X,hX,hx,ht⟩
  · obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (show k ≤ A.card by omega)
    obtain ⟨a,b,c,d,e,f,h,h'⟩ := quadratic_of_general hg (by omega) he
    exact ⟨X,hX.trans hA,hx,⟨a,b,c,d,e,f,h,fun _ hz => h' _ (hX hz)⟩,
      Or.inl (no_three_iff.mpr (hg.mono hX))⟩
  exact ⟨X,hX,hx,(parallel_of_line ht).quadratic,Or.inr ht⟩

end Directions.BandGap.Lift
