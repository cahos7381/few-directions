module

public import Directions.NearMinimum.RichLimit
public import Addenda.Results.RichLinear
public import Addenda.Results.RichSpectrum
public import Directions.NearMinimum.RichOrdinary

/-!
# Directions with a convex subset of size n^(31/46 + epsilon)
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Rich

/-- A fully internal specialization using the project's sweep proof. -/
theorem direction_cross_sweep {O V : Finset ℂ} {D : ℕ} (hd : 0<D) (hn : 0<O.card)
    (hs : V.card ≤ O.card) (hv : ∀ x ∈ V, Vertex V x)
    (hm : (Third.crossCodes V O).card ≤ 2*D*O.card)
    (ht : (10^19*D^3)^10*O.card^7 ≤ V.card^10) :
    ∃ A ⊆ O, ∃ W ⊆ V, General (A ∪ W) ∧ OnConic (A ∪ W) ∧
      V.card ≤ 4*W.card ∧ 2*O.card ≤ 3*A.card := by
  apply ordinary_input.cross hd hn hm hs hv
  have hl : 3*(divisor D*32768) ≤ 10^19*D^3 := by
    unfold divisor
    linarith only [Nat.zero_le (D^3)]
  have hh := (Nat.mul_le_mul_right (O.card^7) (Nat.pow_le_pow_left hl 10)).trans ht
  have hz := Nat.pow_le_pow_left hh 2
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at hz
  exact hz

/-- The large-n spectrum, minimum and affine class count under an explicit
    analytic input. Neither numerator nor denominator needs to be reduced. -/
theorem direction_spectrum_rational (hi : FiveParameter) {a d : ℕ} (hd : 0 < d)
    (ha : 31*d < 46*a) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 2 ≤ k → n^a ≤ (n-k)^d →
      IsLeast {m | Attains n k m} (denseValue n k) ∧
      ∀ m : ℕ, (Attains n k m ↔ denseTest n k m) ∧
        Cardinal.mk (multiClasses n k m) = denseCard n k m := by
  obtain ⟨L,b,N,hl,hb,h,hn,hu⟩ := hi.eventually 1 hd ha
  refine ⟨N,?_⟩
  intro n k he hk hp
  obtain ⟨C,hc,ht,hs⟩ := hull_sz h hl hb (by omega) (hu _ _ he hp)
  exact ⟨dense_minimum hc ht hk hs,fun _ =>
    ⟨dense_spectrum hc ht hk hs,dense_count hc ht hk hs⟩⟩

theorem direction_conic_rational (hi : FiveParameter) {a d D : ℕ} (hd : 0<d)
    (ha : 31*d < 46*a) (hD : 2 ≤ D) :
    ∃ N : ℕ, ∀ P V : Finset ℂ, N ≤ P.card → P.card^a ≤ V.card^d →
      General P → V ⊆ P → (∀ x ∈ V, Vertex V x) → (lines P).card ≤ D*P.card →
      ∃ U ⊆ P, OnConic U ∧ P.card ≤ U.card+2*(D-1) ∧
        ∀ B ⊆ P, OnConic B → 2*D+2 < B.card → B ⊆ U := by
  obtain ⟨L,b,N,hl,hb,h,_,hu⟩ := hi.eventually ((D+1)/2) hd ha
  refine ⟨max N (9000000*D^7),?_⟩
  intro P V hn he hg hs hv hm
  exact linear_conic_sz h hl hb hD hg hs hv (max_le_iff.mp hn).2 hm
    (hu _ _ (max_le_iff.mp hn).1 he)

end Directions
