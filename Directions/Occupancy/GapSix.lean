module

public import Directions.Occupancy.Five
public import Directions.Occupancy.FiniteImage

/-!
# Excluding the even value 2n−6

The only new analytic ingredient is the unique diagonal bound for an
arbitrary finite subset of the unit circle. Once the restricted product
is full, the signed inverse theorem forces odd width.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {A : Finset ℂˣ}

theorem complete_six (ha : AntipodeFree (coords A)) (hu : UnitSet (coords A))
    (hm : width A + 4 ≤ 2*A.card) : A*A = restricted A := by
  have hl := card_le_card (codes_mono (subset_insert 0 (coords A)))
  rw [card_codes_units hu] at hl
  unfold width at hm
  refine Subset.antisymm ?_ (restricted_subset A)
  intro d hd
  by_contra hn
  have hmiss : d ∈ missing A := mem_sdiff.mpr ⟨hd,hn⟩
  obtain ⟨x,hx,rfl⟩ := exists_square_of_missing hmiss
  have hbound := Approximation.circle_bound hu hx (by
    intro a ha' b hb he
    have hab := eq_of_missing ha' hb (show a*b ∈ missing A by rwa [he])
    rw [← hab] at he
    have he' := (sign.roots a x he).resolve_right (fun h => from_free ha x hx (h ▸ ha'))
    exact ⟨he',hab.symm.trans he'⟩)
  omega

theorem signed_full (hu : UnitSet (coords A)) (hfull : A*A = restricted A) :
    (Signed.signed (-1 : ℂˣ) A).card = width A := by
  have he : (coords (Signed.signed (-1 : ℂˣ) A)).image (-·) = codes (insert 0 (coords A)) := by
    rw [codes_centre hu, codes_units hu, ← hfull, Signed.signed, coords_union,
      image_union]
    congr 1
    simp [coords, translate, Signed.diagonal, image_image, Function.comp_def, pow_two]
  rw [width, ← he, card_image_of_injective _ neg_injective, card_coords]

theorem odd_full (h1 : 1 ∈ A) (ha : AntipodeFree (coords A)) (hu : UnitSet (coords A))
    (hm : width A < 2*A.card) (hfull : A*A = restricted A) : Odd (width A) := by
  have he := signed_full hu hfull
  have hs : Signed.Small (-1 : ℂˣ) A := ⟨sign,from_free ha,h1,by omega⟩
  obtain ⟨H,hH⟩ := hs.hyper
  have hf := quotient hH.group
  have ho := odd_subgroup hH.group (hH.sign_out hs)
  have hp := (from_transversal (hH.reduced hs hf)).pos
  rw [← he, hH.count hs hf]
  exact Odd.mul (by rw [Nat.odd_iff]; omega) ho

end Phase

variable {n m : ℕ} {P : Finset ℂ} {p : ℂ}

/-- The parity obstruction for a centred ellipse needs no lower bound on n. -/
theorem centred_six_odd (hg : General P) (hp : p ∈ P) (he : CentredEllipse P p)
    (hm : (lines P).card + 6 ≤ 2*P.card) : Odd (lines P).card := by
  obtain ⟨F,B,hf,heq,hc,h1,hu⟩ := he.normal hp (by omega)
  have hg' := hg.image_affine F
  rw [heq] at hg'
  have hl := card_codes_affine F P
  rw [heq, ← card_lines P] at hl
  obtain ⟨A,rfl⟩ := exists_lift hu
  rw [card_coords] at hc
  have hw : Phase.width A + 4 ≤ 2*A.card := by unfold Phase.width; omega
  have ha := hg'.antipodeFree hu
  rw [← hl]
  exact Phase.odd_full (mem_coords.mp h1) ha hu (by omega) (Phase.complete_six ha hu hw)

theorem exclude_six (hn : 60000 ≤ n) (h : m + 6 = 2*n) :
    m ∉ spectrum n := by
  rintro ⟨P,p,rfl,hg,hi,rfl⟩
  have ho := centred_six_odd hg hi.1 (single_five hn hg hi (by omega)) h.le
  rw [Nat.odd_iff] at ho
  omega

theorem cyclic_six_iff (hn : 60000 ≤ P.card) (hm : m+6 ≤ 2*P.card) :
    (General P ∧ SingleInterior P p ∧ (lines P).card = m) ↔
    ∃ q h, InPattern P p q h ∧ m = (2*q-1)*h := by
  constructor
  · rintro ⟨hg,hi,rfl⟩
    have he := single_five hn hg hi (by omega)
    have ho := centred_six_odd hg hi.1 he hm
    rw [Nat.odd_iff] at ho
    exact centred_cyclic hg hi.1 he (by omega)
  · rintro ⟨q,h,hs,rfl⟩
    exact hs.valid

theorem spectrum_six_iff (hn : 60000 ≤ n) (hm : m+6 ≤ 2*n) :
    m ∈ spectrum n ↔ ∃ q h, Feasible n m q h := by
  rcases hm.eq_or_lt with h|h
  · refine iff_of_false (exclude_six hn h) ?_
    rintro ⟨q,k,hk⟩
    have ho := hk.odd
    rw [Nat.odd_iff] at ho
    omega
  exact spectrum_seven_iff hn (by omega)

theorem spectrum_prime_six (hn : 60000 ≤ n) (hm : m+6 ≤ 2*n) :
    m ∈ spectrum n ↔ Odd m ∧
      ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m + m/p + 2 :=
  (spectrum_six_iff hn hm).trans feasible_prime_iff

/-- Direct statement over the real affine plane. -/
theorem direction_spectrum_six {n m : ℕ} (hn : 60000 ≤ n) (hm : m+6 ≤ 2*n) :
    (∃ P : Finset ℂ, P.card = n ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x,y,z} : Set ℂ)) ∧
      (∃! x, x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ))) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
    Odd m ∧ ∃ p, Nat.Prime p ∧ p%4 = 3 ∧ p ∣ m ∧ 2*n ≤ m + m/p + 2 := by
  have he := spectrum_prime_six hn hm
  rw [← literal_spectrum] at he
  exact he

end Directions
