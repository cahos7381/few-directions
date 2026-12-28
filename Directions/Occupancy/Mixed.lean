module

public import Directions.Occupancy.GapSix
public import Directions.Vendor.PaperLib.Kneser

/-!
# A two-part obstruction for signed restricted products

Mixed products can form a separate class of directions. Kneser's theorem
then puts the two inputs in dense cosets of a common period. A putative
missing square either has no radial partner or a dense partner. In both
cases the count is at least twice the input size minus two.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Signed

def radii (A : Finset ℂˣ) := translate (-1 : ℂˣ) (Signed.diagonal A)

def total (A : Finset ℂˣ) := restricted A ∪ radii A

variable {A B X Y M H : Finset ℂˣ} {u v z : ℂˣ}

theorem mem_radii : z ∈ radii A ↔ ∃ x ∈ A, -(x*x) = z := by
  simp [radii, translate, Signed.diagonal, image_image]

theorem radial_mem (hu : u ∈ A) : -(u*u) ∈ radii A :=
  mem_radii.mpr ⟨_,hu,rfl⟩

theorem radii_card (ha : AntipodeFree (coords A)) : (radii A).card = A.card := by
  rw [radii,card_translate,(from_free ha).diagonal_card sign]

theorem total_card (hu : UnitSet (coords A)) : (total A).card = width A := by
  have he : (coords (total A)).image (-·) = codes (insert 0 (coords A)) := by
    rw [codes_centre hu, codes_units hu,total,coords_union,image_union]
    congr 1
    simp [radii, coords, translate, Signed.diagonal, image_image, Function.comp_def, pow_two]
  rw [width,← he,card_image_of_injective _ neg_injective,card_coords]

theorem period_group (h : M.Nonempty) : IsFiniteSubgroup M.mulStabilizer :=
  ⟨one_mem_mulStabilizer h, mul_mem_mulStabilizer h, inv_mem_mulStabilizer h⟩

theorem period_closed (h : M*H = M) (hz : z ∉ M) (hh : IsFiniteSubgroup H) :
    Disjoint M (translate z H) := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨w,hw,rfl⟩ := mem_translate_iff.mp hx'
  have := mul_mem_mul hx (hh.inv_mem hw)
  rw [h,mul_inv_cancel_right] at this
  exact hz this

theorem pair_bound (hh : IsFiniteSubgroup H) (hu : u ∈ A) (hv : v ∈ A)
    (hne : power H.card u ≠ power H.card v) :
    A.card + 2*H.card ≤ (part A H u).card + (part A H v).card + (A*H).card :=
  (quotient hh).pair_size hu hv fun he => hne (congrArg Units.val he)

theorem radial_overlap (hh : IsFiniteSubgroup H) (ha : AntipodeFree (coords A))
    (hl : (A*H).card < A.card + H.card) (hu : u ∈ A) :
    (radii A ∩ translate (-(u*u)) H).card ≤ (part A H u).card := by
  have hs : radii A ∩ translate (-(u*u)) H ⊆ radii (part A H u) := by
    intro z hz
    obtain ⟨hz,ht⟩ := mem_inter.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_radii.mp hz
    have eq : power H.card (v*v) = power H.card (u*u) := by
      apply (power_eq hh).mpr
      obtain ⟨b,hb,he⟩ := mem_translate_iff.mp ht
      rw [neg_mul,neg_inj] at he
      exact mem_translate_iff.mpr ⟨b,hb,he⟩
    rw [map_mul,map_mul] at eq
    have he : power H.card v = power H.card u := by
      by_contra hn
      have hpair := pair_bound hh hv hu hn
      have h' : power H.card v = power H.card (-u) := by
        have hv' := (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using eq :
          (power H.card v)^2 = (power H.card u)^2)).resolve_left hn
        by_cases ho : Odd H.card
        · exact hv'.trans (power_neg ho _).symm
        have hx : H.card < 2*(part A H v).card ∨ H.card < 2*(part A H u).card := by omega
        rcases hx with hx|hx
        · exact (ho (odd (u := v) hh ha hx)).elim
        exact (ho (odd (u := u) hh ha hx)).elim
      exact separated (u := v) (v := u) hh ha (by
        change H.card < (part A H v).card + (part A H u).card
        omega) h'
    exact radial_mem (mem_inter.mpr ⟨hv,(power_eq hh).mp he⟩)
  exact (card_le_card hs).trans (by rw [radii,card_translate]; exact card_image_le)

theorem mixed_count (ha : AntipodeFree (coords A)) (hs : M ⊆ total A)
    (hd : Disjoint M (radii A)) (hb : B ⊆ restricted A) (hd' : Disjoint M B) :
    M.card + A.card + B.card ≤ (total A).card + (radii A ∩ B).card := by
  have hl := card_le_card (union_subset hs
    (union_subset (show radii A ⊆ total A from subset_union_right ..)
      (hb.trans (subset_union_left ..))))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd,hd'⟩)] at hl
  have he := card_union_add_card_inter (radii A) B
  rw [radii_card ha] at he
  omega

theorem separated_layer (ha : AntipodeFree (coords A)) (hh : IsFiniteSubgroup H)
    (hs : M ⊆ total A) (hd : Disjoint M (radii A)) (hne : M.Nonempty)
    (hc : M*H = M) (hout : ∀ t ∈ A, t*t ∉ M)
    (hb : (A*H).card ≤ M.card + H.card) (hm : (total A).card + 2 ≤ 2*A.card)
    (hu : u ∈ A) (hmiss : u*u ∉ restricted A) : False := by
  have hM : M.card + A.card ≤ (total A).card := by
    have h := card_le_card (union_subset hs (show radii A ⊆ total A from subset_union_right ..))
    rwa [card_union_of_disjoint hd,radii_card ha] at h
  have hsign : (-1 : ℂˣ) ∉ H := by
    intro hneg
    have ht : 2 * A.card ≤ (A*H).card := by
      have hs' : translate (-1 : ℂˣ) A ⊆ A*H := by rw [mul_comm]; exact translate_subset_mul hneg
      have hl := card_le_card (union_subset (subset_mul_left A hh.one_mem) hs')
      rwa [card_union_of_disjoint (from_free ha).disjoint,card_translate,← two_mul] at hl
    have hlarge : H.card ≤ M.card := by
      obtain ⟨z,hz⟩ := hne
      have := card_le_card (translate_subset_mul (B := H) hz)
      rwa [hc,card_translate] at this
    omega
  have hodd := odd_subgroup hh hsign
  rw [Nat.odd_iff] at hodd
  let C := part A H u
  have hthin : 2*C.card ≤ H.card+2 := by
    by_contra! h
    apply hmiss
    exact dense_pair square_bound_units hh (show C ⊆ translate u H from inter_subset_right)
      (show C ⊆ translate u H from inter_subset_right) part_sub part_sub (by omega)
      (self_mem_translate hh.one_mem)
  by_cases hpartner : ∃ v ∈ A, -(v*v) ∈ translate (u*u) H
  · obtain ⟨v,hv,hv'⟩ := hpartner
    have hp : translate (v*v) H = translate (-(u*u)) H := by
      apply hh.coset_eq
      obtain ⟨z,hz,he⟩ := mem_translate_iff.mp hv'
      exact mem_translate_iff.mpr ⟨_,hz,by rw [neg_mul,he,neg_neg]⟩
    have hn : power H.card u ≠ power H.card v := by
      intro he
      have heq : translate (v*v) H = translate (u*u) H := by
        apply hh.coset_eq
        rw [← power_eq hh,map_mul,map_mul,he]
      have hneg : (-1 : ℂˣ) ∈ H := by
        have hs' : -(u*u) ∈ translate (u*u) H := heq ▸ hp.symm ▸ self_mem_translate hh.one_mem
        rw [← mul_neg_one (u*u), mem_translate_self] at hs'
        exact hs'
      exact hsign hneg
    have hp' := pair_bound hh hu hv hn
    have hl : translate (v*v) H ⊆ restricted A :=
      dense_pair square_bound_units hh (show part A H v ⊆ translate v H from inter_subset_right)
        (show part A H v ⊆ translate v H from inter_subset_right) part_sub part_sub
        (by unfold C at hthin; omega)
    have hm' := mixed_count ha hs hd hl (period_closed hc (hout _ hv) hh)
    rw [card_translate,hp] at hm'
    have hsize := single_size hh hu
    have := radial_overlap hh ha (by omega) hu
    unfold C at hthin
    omega
  let B := translate u (C.erase u)
  have hsub : B ⊆ translate (u*u) H := by
    rw [← translate_trans]
    exact translate_mono _ ((erase_subset ..).trans inter_subset_right)
  have hb' : B ⊆ restricted A := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp hz
    exact mul_mem_restricted hu (part_sub (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm
  have hd' : Disjoint (radii A) B := by
    refine disjoint_left.mpr fun z hz hb' => ?_
    obtain ⟨v,hv,rfl⟩ := mem_radii.mp hz
    exact hpartner ⟨v,hv,hsub hb'⟩
  have ht := mixed_count ha hs hd hb'
    ((period_closed hc (hout _ hu) hh).mono_right hsub)
  rw [disjoint_iff_inter_eq_empty.mp hd',card_empty] at ht
  have he : B.card+1 = C.card := by
    rw [show B = _ from rfl,card_translate,card_erase_add_one (show u ∈ C from
      mem_inter.mpr ⟨hu,self_mem_translate hh.one_mem⟩)]
  have hf := single_size hh hu
  unfold C at he
  omega

/-- A partition whose mixed products meet neither signed diagonal can
never occur in a counterexample to completeness. -/
theorem mixed_obstruction (ha : AntipodeFree (coords A)) (hm : (total A).card+2 ≤ 2*A.card)
    (hmiss : (missing A).Nonempty) (he : A = X ∪ Y) (hx : X.Nonempty) (hy : Y.Nonempty)
    (hout : ∀ u ∈ A, u*u ∉ X*Y) (hneg : ∀ u ∈ A, -(u*u) ∉ X*Y) : False := by
  have xs : X ⊆ A := he.symm ▸ subset_union_left ..
  have ys : Y ⊆ A := he.symm ▸ subset_union_right ..
  have hs : X*Y ⊆ total A := by
    intro t ht
    obtain ⟨x,hx',y,hy',rfl⟩ := mem_mul.mp ht
    have hn : x ≠ y := by
      rintro rfl
      exact hout _ (xs hx') (mul_mem_mul hx' hy')
    exact mem_union_left _ (mul_mem_restricted (xs hx') (ys hy') hn)
  have hd : Disjoint (X*Y) (radii A) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x,hx',rfl⟩ := mem_radii.mp hz'
    exact hneg _ hx' hz
  obtain ⟨z,hz⟩ := hmiss
  obtain ⟨u,hu,rfl⟩ := exists_square_of_missing hz
  have hp := hx.mul hy
  apply separated_layer ha (period_group hp) hs hd hp (mul_mulStabilizer_eq_self hp)
    hout _ hm hu (mem_sdiff.mp hz).2
  rw [he,union_mul]
  exact (card_union_le ..).trans (card_mul_stabilizer_add_le hx hy)

/-- If all squares lie in two distinct cosets with three distinct product
cosets, partition by the coset containing the square. -/
theorem split_square (ha : AntipodeFree (coords A)) (hm : (total A).card+3 ≤ 2*A.card)
    (hmiss : (missing A).Nonempty) (h1 : 1 ∈ A) (hh : IsFiniteSubgroup H)
    {g : ℂˣ} (hg : g ∈ Signed.diagonal A) (hn : g ∉ H) (hn' : g*g ∉ H)
    (hs : Signed.diagonal A ⊆ H ∪ translate g H) : False := by
  let X := A.filter (fun x => x*x ∈ H)
  let Y := A.filter (fun y => y*y ∈ translate g H)
  have he : A = X ∪ Y := by
    refine Subset.antisymm ?_ (union_subset (filter_subset ..) (filter_subset ..))
    intro x hx
    rcases mem_union.mp (hs (mem_image_of_mem (fun x => x*x) hx)) with ht|ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,ht⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,ht⟩)
  have hx : X.Nonempty := ⟨1,mem_filter.mpr ⟨h1,by rw [one_mul]; exact hh.one_mem⟩⟩
  have hy : Y.Nonempty := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    exact ⟨_,mem_filter.mpr ⟨hy,self_mem_translate hh.one_mem⟩⟩
  have hxy (z : ℂˣ) (hz : z ∈ X*Y) : z*z ∈ translate g H := by
    obtain ⟨x,hx',y,hy',rfl⟩ := mem_mul.mp hz
    rw [mul_mul_mul_comm]
    have h := mul_mem_mul (mem_filter.mp hx').2 (mem_filter.mp hy').2
    rwa [mul_translate,hh.mul_self] at h
  have hd (u : ℂˣ) (hu : u ∈ A) : u*u*(u*u) ∉ translate g H := by
    intro ht
    rcases mem_union.mp (hs (mem_image_of_mem (fun x => x*x) hu)) with h|h
    · exact disjoint_left.mp (hh.disjoint_of_notMem hn) (hh.mul_mem h h) ht
    have h' := mul_mem_mul h h
    rw [hh.mul_coset] at h'
    have hd' : translate g H ≠ translate (g*g) H := by
      intro hne
      have hgg : g*g ∈ translate g H := hne.symm ▸ self_mem_translate hh.one_mem
      exact hn (mem_translate_self.mp hgg)
    exact disjoint_left.mp (hh.disjoint_of_ne hd') ht h'
  exact mixed_obstruction ha (by omega) hmiss he hx hy (fun u hu h => hd u hu (hxy _ h))
    (fun u hu h => hd u hu (by simpa only [neg_mul_neg] using hxy _ h))

theorem split_subgroup (ha : AntipodeFree (coords A)) (hm : (total A).card+2 ≤ 2*A.card)
    (hmiss : (missing A).Nonempty) (h1 : 1 ∈ A) (hh : IsFiniteSubgroup H)
    (hd : Signed.diagonal A ⊆ H) (hy : (A \ H).Nonempty) (hs : (-1 : ℂˣ) ∈ H) : False := by
  have hx : (A ∩ H).Nonempty := ⟨1,mem_inter.mpr ⟨h1,hh.one_mem⟩⟩
  have hout (z : ℂˣ) (hz : z ∈ H) : z ∉ (A ∩ H)*(A \ H) := by
    intro ht
    obtain ⟨x,hx',y,hy',rfl⟩ := mem_mul.mp ht
    have hxy := hh.mul_mem (hh.inv_mem (mem_inter.mp hx').2) hz
    rw [inv_mul_cancel_left] at hxy
    exact (mem_sdiff.mp hy').2 hxy
  apply mixed_obstruction ha hm hmiss (by ext; simp) hx hy
  · exact fun _ h => hout _ (hd (mem_image_of_mem _ h))
  intro u hu
  rw [← neg_one_mul]
  exact hout _ (hh.mul_mem hs (hd (mem_image_of_mem _ hu)))

theorem split_even (ha : AntipodeFree (coords A)) (hm : (total A).card+3 ≤ 2*A.card)
    (hmiss : (missing A).Nonempty) (h1 : 1 ∈ A) (hh : IsFiniteSubgroup H)
    (he : Signed.diagonal A * Signed.diagonal A = H) (hs : (-1 : ℂˣ) ∈ H) : False := by
  have hd : Signed.diagonal A ⊆ H := by
    rw [← he]
    exact subset_mul_left _ (show 1 ∈ Signed.diagonal A from mem_image.mpr ⟨1,h1,one_mul _⟩)
  have hy : (A \ H).Nonempty := by
    by_contra! hn
    have hA : A ⊆ H := sdiff_eq_empty_iff_subset.mp hn
    have ht : H ⊆ Signed.diagonal H := by
      have hp := TwoAtom.prod_sub hh hA hA
      have hw := image_mono (fun x => x*x) hp
      exact ((Signed.diagonal_prod A).trans he).symm.subset.trans hw
    have hi := card_image_iff.mp (le_antisymm card_image_le (card_le_card ht))
    exact sign.ne (hi hs hh.one_mem (show (-1 : ℂˣ)*(-1) = 1*1 by simp))
  exact split_subgroup ha (by omega) hmiss h1 hh hd hy hs

end Phase

end Directions
