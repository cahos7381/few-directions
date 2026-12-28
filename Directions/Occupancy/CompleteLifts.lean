module

public import Directions.Occupancy.Cyclic

/-!
# Realization and arbitrary deletions for general cyclic patterns
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {q h : ℕ} {S B : Finset ℂ} {x z : ℂ}

theorem Pattern.choice (hs : Pattern S q) (hx : x ∈ roots (2*q)) : x ∈ S ∨ -x ∈ S := by
  have hp : 0 < 2*q := by have := hs.pos; omega
  have ht : S.image (-·) ⊆ roots (2*q) := by
    apply image_subset_iff.mpr
    intro t ht
    rw [mem_roots hp, (even_two_mul q).neg_pow]
    exact (mem_roots hp).mp (hs.sub ht)
  have hd : Disjoint S (S.image (-·)) := by
    refine disjoint_left.mpr fun _ h h' => ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
    exact hs.free _ hu h
  have he := eq_of_subset_of_card_le (union_subset hs.sub ht) (by
    rw [card_union_of_disjoint hd, card_image_of_injective _ neg_injective,
      card_roots hp, hs.size, two_mul])
  exact (mem_union.mp (he.symm.subset hx)).imp_right fun h => by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    rwa [neg_neg]

theorem Pattern.rotate (hs : Pattern S q) (hx : x ∈ S) {c : ℂ} (hc : c^2 = -1) :
    c*x ∈ S ∨ -(c*x) ∈ S := by
  have hp : 0 < 2*q := by have := hs.pos; omega
  apply hs.choice
  rw [mem_roots hp, mul_pow, (mem_roots hp).mp (hs.sub hx), mul_one, pow_mul,
    hc, hs.even.neg_one_pow]

theorem Pattern.covered (hs : Pattern S q) : Covered S := by
  intro u hu
  rcases hs.rotate hu I_sq with h | h
  · have := mul_mem_mul h h
    rwa [← pow_two (_ * _ : ℂ), mul_pow, I_sq, neg_one_mul] at this
  · have := mul_mem_mul h h
    rwa [← pow_two (-(_ * _) : ℂ),neg_sq,mul_pow,I_sq,neg_one_mul] at this

theorem Pattern.quarter (hs : Pattern S q) (ho : Odd h) :
    ∃ t ∈ S, I^h*t ∈ S := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by rw [hs.size]; have := hs.pos; omega)
  rcases hs.rotate hx (rot_sq ho) with h | h
  · exact ⟨x,hx,h⟩
  · exact ⟨_,h,by rw [mul_neg, ← mul_assoc, ← pow_two, rot_sq ho, neg_one_mul,neg_neg]; exact hx⟩

theorem Pattern.rim_sub (hs : Pattern S q) (ho : Odd h) :
    ∃ F : PlaneMap, F 0 = 0 ∧ (rim h).image F ⊆ lift h S := by
  obtain ⟨t,ht,hi⟩ := hs.quarter ho
  obtain ⟨c,hc⟩ := root_exists ho.pos (unit_ne (hs.units _ ht))
  have hn : c ≠ 0 := fun he => unit_ne (hs.units _ ht) (by rw [← hc,he,zero_pow ho.pos.ne'])
  refine ⟨multiplyBy c hn, by simp, image_subset_iff.mpr fun z hz => ?_⟩
  rw [mem_lift ho.pos, multiplyBy_apply, mul_pow, hc]
  rcases (mem_rim ho.pos).mp hz with he | he
  · rwa [he,mul_one]
  · rwa [he,mul_comm]

theorem Fits.general (hs : Fits B S q h) : General (insert 0 B) :=
  (general_figure hs.odd hs.pattern.units hs.pattern.free).mono (insert_subset_insert _ hs.sub)

theorem Fits.units (hs : Fits B S q h) : UnitSet B :=
  fun _ hx => hs.pattern.units.lifted hs.odd.pos _ (hs.sub hx)

theorem Fits.interior (hs : Fits B S q h) : SingleInterior (insert 0 B) 0 := by
  obtain ⟨F,hf,hsub⟩ := hs.pattern.rim_sub hs.odd
  let R := (insert 0 B).image F.symm
  let T := R ∩ model h
  have hr : 0 ∈ R := mem_image.mpr ⟨0,mem_insert_self ..,by
    exact F.injective (by simp [hf])⟩
  have ht : 0 ∈ T := mem_inter.mpr ⟨hr,mem_insert_self ..⟩
  have hle : ((rim h \ T).image F) ⊆ lift h S \ B := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    refine mem_sdiff.mpr ⟨hsub (mem_image_of_mem _ hu), fun hm => hn ?_⟩
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_, mem_insert_of_mem hm, F.symm_apply_apply u⟩,
      mem_insert_of_mem hu⟩
  have hc := card_le_card hle
  rw [card_image_of_injective _ F.injective] at hc
  have := hs.few
  have hi := singleInterior_after_deletions (by have := hs.large; omega)
    hs.odd ht (show T ⊆ model h from inter_subset_right) (by omega)
  have hu := (hi.image_affine F).2.1
  rw [hf] at hu
  have hb : T.image F ⊆ insert 0 B := by
    have := image_mono F (show T ⊆ R from inter_subset_left)
    unfold R at this
    rw [image_image] at this
    simpa [Function.comp_def] using this
  have hi' := interior_mono (convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr hb)) hu
  refine ⟨mem_insert_self ..,hi',Set.Subset.antisymm ?_ ?_⟩
  · intro t ht
    have hn : t ≠ 0 := by
      rintro rfl
      exact Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi' ht
    exact mem_erase.mpr ⟨hn,extremePoints_convexHull_subset ht⟩
  · intro t ht
    obtain ⟨hn,hm⟩ := mem_erase.mp ht
    exact extreme_of_unit (fun u hu => (mem_insert.mp hu).elim (by rintro rfl; simp)
      (fun hx => (hs.units _ hx).le)) hm (hs.units _ ((mem_insert.mp hm).resolve_left hn))

theorem Fits.chords (hs : Fits B S q h) :
    codes B = (lift h (S*S)).image (-·) := by
  have hp := hs.odd.pos
  have hu := hs.pattern.units
  have hsize := hs.large
  refine Subset.antisymm ((codes_mono hs.sub).trans
    (chords_lift (by omega) hu).subset) ?_
  intro d hd
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
  have hw0 := unit_ne ((hu.prod hu).lifted hp _ hw)
  obtain ⟨x,hx,y,hy,he⟩ := mem_mul.mp ((mem_lift hp).mp hw)
  have hx0 := unit_ne (hu _ hx)
  by_contra hn
  let D := lift h S \ B
  have hn' : Polynomial.nthRootsFinset h x ⊆
      D ∪ D.image (w / ·) ∪ Polynomial.nthRootsFinset 2 w := by
    intro t ht
    rw [Polynomial.mem_nthRootsFinset hp] at ht
    have ht' := (mem_lift hp).mpr (show t^h ∈ S by rwa [ht])
    have ht0 := unit_ne (hu.lifted hp _ ht')
    have hv : w/t ∈ lift h S := by
      rw [mem_lift hp, div_pow, ht, ← he, mul_div_cancel_left₀ _ hx0]
      exact hy
    by_cases htB : t ∈ B
    · by_cases hvB : w/t ∈ B
      · by_cases hne : t = w/t
        · exact mem_union_right _ ((Polynomial.mem_nthRootsFinset (by decide : 0 < 2) w).mpr
            (by rw [pow_two, ← (eq_div_iff ht0).mp hne]))
        have := code_sub_mem htB hvB hne
        rw [code_chord (hs.units _ htB) (hs.units _ hvB) hne, mul_div_cancel₀ _ ht0] at this
        exact (hn this).elim
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨_, mem_sdiff.mpr ⟨hv,hvB⟩,div_div_cancel₀ hw0⟩))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨ht',htB⟩))
  have hc := (card_le_card hn').trans (card_union_le _ _)
  rw [root_card hp hx0,root_card (by decide) hw0] at hc
  have hu' := card_union_le D (D.image (w / ·))
  have hi := card_image_le (s := D) (f := (w / ·))
  have hf : 2*D.card + 3 ≤ h := hs.few
  omega

theorem Fits.directions (hs : Fits B S q h) :
    codes (insert 0 B) = (lift h (S*S)).image (-·) := by
  have hl := hs.large
  apply Subset.antisymm
  · have hb : insert 0 B ⊆ figure h S := insert_subset_insert _ hs.sub
    exact (codes_mono hb).trans (codes_figure (by omega) hs.odd hs.pattern.units
      hs.pattern.covered).subset
  exact hs.chords.symm.subset.trans (codes_mono (subset_insert ..))

theorem Fits.count (hs : Fits B S q h) :
    (lines (insert 0 B)).card = (2*q-1)*h := by
  have hu := hs.pattern.units
  rw [card_lines, hs.directions, card_image_of_injective _ neg_injective,
    card_lift hs.odd.pos (hu.prod hu), ← hs.pattern.products, Nat.add_sub_cancel]

theorem Fits.zero (hs : Fits B S q h) : 0 ∉ B :=
  fun hx => unit_ne (hs.units _ hx) rfl

theorem Fits.points (hs : Fits B S q h) :
    (insert 0 B).card + (lift h S \ B).card = q*h+1 := by
  rw [card_insert_of_notMem hs.zero, ← hs.size]
  omega

end Phase

end Directions
