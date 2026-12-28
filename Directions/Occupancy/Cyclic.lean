module

public import Directions.Occupancy.SignedInverse
public import Directions.Occupancy.Quartet

/-!
# The general cyclic model for one interior point

S selects one point from every antipodal pair of 2q-th roots of unity.
Its product set misses exactly one root. All vertices are obtained by
lifting S to h-th roots and deleting fewer than half a layer.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

structure Pattern (S : Finset ℂ) (q : ℕ) : Prop where
  even : Even q
  pos : 2 ≤ q
  sub : S ⊆ roots (2*q)
  size : S.card = q
  free : AntipodeFree S
  products : (S*S).card + 1 = 2*q

/-- The number of missing vertices is recorded, including the case zero. -/
structure Fits (A S : Finset ℂ) (q h : ℕ) : Prop where
  pattern : Pattern S q
  odd : Odd h
  sub : A ⊆ lift h S
  few : 2*(lift h S \ A).card + 3 ≤ h

variable {A H U : Finset ℂˣ} {u v : ℂˣ} {S B : Finset ℂ} {h q : ℕ}

theorem Pattern.units (hs : Pattern S q) : UnitSet S :=
  fun _ hx => roots_unit (by have := hs.pos; omega) (hs.sub hx)

theorem Fits.size (hs : Fits B S q h) :
    (lift h S \ B).card + B.card = q*h := by
  rw [← hs.pattern.size, ← card_lift hs.odd.pos hs.pattern.units]
  exact card_sdiff_add_card_eq_card hs.sub

theorem Fits.large (hs : Fits B S q h) : 3 ≤ h := by have := hs.few; omega

theorem sign : Signed.Sign (-1 : ℂˣ) := by
  refine ⟨?_, by simp, fun x y he => ?_⟩
  · intro he
    have hh := congrArg Units.val he
    norm_num at hh
  have he' : (x:ℂ)^2 = (y:ℂ)^2 := by
    rw [pow_two,pow_two]
    exact congrArg Units.val he
  simpa only [neg_one_mul] using
    (sq_eq_sq_iff_eq_or_eq_neg.mp he').imp (Units.ext) (fun h => (Units.ext h : x = -y))

theorem quotient (hh : IsFiniteSubgroup H) : Signed.QuotientBy H (powMonoidHom H.card) := by
  refine ⟨hh, fun u v => ?_⟩
  rw [← power_eq hh]
  exact ⟨fun he => congrArg Units.val he, fun he => Units.ext he⟩

theorem odd_subgroup (hh : IsFiniteSubgroup H) (hn : (-1 : ℂˣ) ∉ H) : Odd H.card := by
  apply Nat.not_even_iff_odd.mp
  intro he
  exact hh.pow_ne_one hn (by simp [he.neg_one_pow])

theorem from_free (ha : AntipodeFree (coords A)) : Signed.Free (-1 : ℂˣ) A := by
  intro x hx hn
  rw [neg_one_mul] at hn
  exact ha _ (mem_coords.mpr hx) ((mem_coords (u := -x)).mpr hn)

theorem to_free (ha : Signed.Free (-1 : ℂˣ) A) : AntipodeFree (coords A) := by
  intro t ht hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  apply ha _ hx
  rw [neg_one_mul]
  exact (mem_coords (u := -x)).mp hn

theorem from_transversal (ht : Signed.Transversal (-1 : ℂˣ) U A) :
    Pattern (coords A) A.card := by
  have he := ht.even
  have hp := card_pos.mpr ht.group.nonempty
  have hsize := ht.size
  refine ⟨he, by obtain ⟨k,hk⟩ := he; omega, ?_, card_coords A, to_free ht.free, ?_⟩
  · rw [← hsize, ← ht.group.coords_eq_roots]
    exact coords_mono ht.sub
  · have hprod : coords A * coords A = coords (A*A) :=
      (image_mul (Units.coeHom ℂ) (s := A) (t := A)).symm
    rw [hprod,card_coords]
    exact ht.card

theorem complete (ha : AntipodeFree (coords A)) (hu : UnitSet (coords A))
    (hm : width A + 5 ≤ 2*A.card) : A*A = restricted A := by
  have hl := card_le_card (codes_mono (subset_insert 0 (coords A)))
  rw [card_codes_units hu] at hl
  unfold width at hm
  refine Subset.antisymm ?_ (restricted_subset A)
  intro d hd
  by_contra hn
  have hmiss : d ∈ missing A := mem_sdiff.mpr ⟨hd,hn⟩
  obtain ⟨x,hx,rfl⟩ := exists_square_of_missing hmiss
  have hbound := Moments.unique_bound (A := A) (B := A) (R := restricted A)
    (f := Units.coeHom ℂ) Units.val_injective (fun _ h₁ _ h₂ => mul_mem_restricted h₁ h₂)
    (by omega) hx hx (by
      intro a ha' b hb he
      have hab := eq_of_missing ha' hb (show a*b ∈ missing A by rwa [he])
      rw [← hab] at he
      have he' := (sign.roots a x he).resolve_right (fun h => from_free ha x hx (h ▸ ha'))
      exact ⟨he',hab.symm.trans he'⟩)
  omega

theorem signed_width (ha : AntipodeFree (coords A)) (hu : UnitSet (coords A))
    (hm : width A + 5 ≤ 2*A.card) : (Signed.signed (-1 : ℂˣ) A).card = width A := by
  have he : (coords (Signed.signed (-1 : ℂˣ) A)).image (-·) = codes (insert 0 (coords A)) := by
    rw [codes_centre hu, codes_units hu, ← complete ha hu hm, Signed.signed, coords_union,
      image_union]
    congr 1
    simp [coords, translate, Signed.diagonal, image_image, Function.comp_def, pow_two]
  rw [width, ← he, card_image_of_injective _ neg_injective, card_coords]

theorem inverse_units_full (h1 : 1 ∈ A) (ha : AntipodeFree (coords A))
    (hm : width A + 3 ≤ 2*A.card) (he : (Signed.signed (-1 : ℂˣ) A).card = width A) :
    ∃ (S : Finset ℂ) (q h : ℕ), Fits (coords A) S q h ∧ width A = (2*q-1)*h := by
  have hs : Signed.Small (-1 : ℂˣ) A := ⟨sign,from_free ha,h1,by omega⟩
  obtain ⟨H,hH⟩ := hs.hyper
  have hf := quotient hH.group
  let f : ℂˣ →* ℂˣ := powMonoidHom H.card
  let S := coords (A.image f)
  let q := (A.image f).card
  have ht : Pattern S q := from_transversal (hH.reduced hs hf)
  have ho := odd_subgroup hH.group (hH.sign_out hs)
  have hc : width A = (2*q-1)*H.card := he.symm.trans (hH.count hs hf)
  have hsub : coords A ⊆ lift H.card S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [mem_lift ho.pos]
    exact mem_coords.mpr (mem_image_of_mem f hx)
  have hnum : q*H.card = (A*H).card := (hf.size A).symm
  have hw := hH.sat_card hs hf
  rw [hH.saturated hs hf, ← hH.signed_eq hs hf, he] at hw
  refine ⟨S,q,H.card,⟨ht,ho,hsub,?_⟩,hc⟩
  rw [card_sdiff_of_subset hsub, card_lift ho.pos ht.units, ht.size, hnum, card_coords]
  have := card_le_card (subset_mul_left A hH.group.one_mem)
  omega

theorem inverse_units (h1 : 1 ∈ A) (ha : AntipodeFree (coords A)) (hu : UnitSet (coords A))
    (hm : width A + 5 ≤ 2*A.card) :
    ∃ (S : Finset ℂ) (q h : ℕ), Fits (coords A) S q h ∧ width A = (2*q-1)*h :=
  inverse_units_full h1 ha (by omega) (signed_width ha hu hm)

theorem inverse (h1 : 1 ∈ B) (ha : AntipodeFree B) (hu : UnitSet B)
    (hm : (codes (insert 0 B)).card + 5 ≤ 2*B.card) :
    ∃ (S : Finset ℂ) (q h : ℕ), Fits B S q h ∧ (codes (insert 0 B)).card = (2*q-1)*h := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  rw [card_coords] at hm
  exact inverse_units (mem_coords.mp h1) ha hu hm

end Phase

end Directions
