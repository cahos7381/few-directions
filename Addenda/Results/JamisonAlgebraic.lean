module

public import Addenda.Configurations.ActualField

/-!
# Finite real affine classes, a common number field, and a finite test at each size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Actual
variable {P : Finset ℂ} {n : ℕ}

/-- At fixed n even the equality case 2m+3 = 3n has only finitely many affine classes. -/
theorem jamison_real_finite (hn : 2<n) :
    {C : Set (Finset ℂ) | ∃ P : Finset ℂ, P.card=n ∧ General P ∧
      2*(lines P).card+2<3*n ∧ affineClass P=C}.Finite := by
  apply (forms_finite hn).subset
  rintro C ⟨P,rfl,hg,hm,rfl⟩
  exact ⟨P,rfl,⟨hg,hm.trans_le (Tight.base _)⟩,rfl⟩

theorem jamison_real_catalog (hn : 2<n) :
    ∃ U : Finset (Finset ℂ),
      (∀ Q∈U, Q.card=n ∧ General Q ∧ 2*(lines Q).card+2<3*n ∧
        0∈Q ∧ 1∈Q ∧ I∈Q ∧ ∀ z∈Q, IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im) ∧
      (∀ P : Finset ℂ, P.card=n → General P → 2*(lines P).card+2<3*n →
        ∃ F : PlaneMap, P.image F ∈ U) ∧
      ((∀ P : Finset ℂ, P.card=n → General P → 2*(lines P).card+3<3*n → Jet.fits P) ↔
        (∀ Q∈U, 2*(lines Q).card+3<3*n → Jet.fits Q)) := by
  let U := (fixed_finite n).toFinset.filter fun Q => 2*(lines Q).card+2<3*n
  refine ⟨U,?_,?_,?_⟩
  · intro Q hQ
    obtain ⟨hQ,hb⟩ := mem_filter.mp hQ
    have he := (fixed_finite n).mem_toFinset.mp hQ
    obtain ⟨hc,hg,_,h₀,h₁,hI⟩ := he
    exact ⟨hc,hg,hb,h₀,h₁,hI,fixed_algebraic ((fixed_finite n).mem_toFinset.mp hQ)⟩
  · intro P he hg hm
    subst n
    obtain ⟨F,hF⟩ := policy.choose (P:=P) ⟨hg,hm.trans_le (Tight.base _)⟩ hn
    exact ⟨F,mem_filter.mpr ⟨(fixed_finite _).mem_toFinset.mpr hF,by rwa [card_lines_affine]⟩⟩
  rw [strict_test hn]
  constructor
  · exact fun h Q hQ => h Q ((fixed_finite n).mem_toFinset.mp (mem_filter.mp hQ).1)
  exact fun h Q hQ hm => h Q (mem_filter.mpr
    ⟨(fixed_finite n).mem_toFinset.mpr hQ,by omega⟩) hm

theorem jamison_real_field (n : ℕ) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧
      ∀ P : Finset ℂ, P.card=n → General P → 2*(lines P).card+2<3*n →
      (∀ a∈P, ∀ b∈P, ∀ c∈P, turn a b c≠0 → ∀ z∈P,
        turn a z c / turn a b c ∈ K ∧ turn a b z / turn a b c ∈ K) ∧
      (2<n → ∀ a∈P, ∀ b∈P, a≠b → ∀ u∈P, ∀ v∈P, ∀ t : ℝ, u-v=t • (b-a) → t∈K) := by
  refine ⟨Actual.field n,finite_extension n,?_⟩
  intro P hc hg hm
  subst n
  have hp : policy P := ⟨hg,hm.trans_le (Tight.base _)⟩
  exact ⟨fun _ ha _ hb _ hc h _ hz => hp.local_coords ha hb hc h hz,
    fun hn _ ha _ hb he _ hu _ hv _ ht => hp.scalar hn ha hb he hu hv ht⟩

theorem jamison_reduce_algebraic (hn : 2<n) :
    (∀ P : Finset ℂ, P.card=n → General P → 2*(lines P).card+3<3*n → Jet.fits P) ↔
    (∀ P : Finset ℂ, P.card=n → General P →
      (∀ z∈P, IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im) →
      2*(lines P).card+3<3*n → Jet.fits P) :=
  single_test hn

end Directions
