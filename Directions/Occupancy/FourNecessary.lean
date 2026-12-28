module

public import Directions.Occupancy.ProductTriples

/-!
# The centred obstruction at 2n−4

For odd n, a new mixed product is forced by the alternating triangle.
Translating all missing labels by that product gives exactly the four
nonidentity fifth roots, and the odd group has order n.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {V X Y A : Finset ℂˣ} {e : ℂˣ}

theorem Coloured.extra (h : Coloured V X Y 0)
    (hd : 4*V.card+3 < 4*(X ∪ Y).card+V.card)
    (hl : (X ∪ Y).card < V.card) :
    ((X*Y) \ Signed.diagonal (X ∪ Y)).Nonempty := by
  rw [sdiff_nonempty]
  intro hs
  have hc : 2 < (V \ samePairs X Y).card := by
    have := h.cap
    have := card_sdiff_add_card_inter V (samePairs X Y)
    have hi : (V ∩ samePairs X Y).card ≤ (samePairs X Y).card := card_le_card inter_subset_right
    omega
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := two_lt_card.mp hc
  exact h.no_triangle hu hv hw uv uw vw (hs (h.path_mixed hd hu hv hw))
    (hs (h.path_mixed hd hu hw hv)) (hs (h.path_mixed hd hv hw hu))

theorem Coloured.labels (h : Coloured V X Y 0)
    (hd : 4*V.card+3 < 4*(X ∪ Y).card+V.card)
    (he : ∀ t ∈ X*Y, t ∉ Signed.diagonal (X ∪ Y) → t = e) :
    TripleLaw (translate e⁻¹ (V \ samePairs X Y)) := by
  intro x hx y hy z hz
  obtain ⟨u,hu,rfl⟩ := mem_translate_iff.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_translate_iff.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_translate_iff.mp hz
  intro uv uw vw
  have step (a b c : ℂˣ) (ha : a ∈ V \ samePairs X Y)
      (hb : b ∈ V \ samePairs X Y) (hc : c ∈ V \ samePairs X Y)
      (hn : e⁻¹*a*(e⁻¹*b) ≠ e⁻¹*c) : a*b/c ∈ Signed.diagonal (X ∪ Y) := by
    by_contra hs
    have eq := div_eq_iff_eq_mul.mp (he _ (h.path_mixed hd ha hb hc) hs)
    apply hn
    rw [mul_mul_mul_comm,eq,← mul_assoc,inv_mul_cancel_right]
  by_contra! hn
  exact h.no_triangle hu hv hw (fun e => uv (by rw [e])) (fun e => uw (by rw [e]))
    (fun e => vw (by rw [e])) (step _ _ _ hu hv hw hn.1)
    (step _ _ _ hu hw hv hn.2.1) (step _ _ _ hv hw hu hn.2.2)

theorem PairData.fifth_group (h : PairData V X Y 0)
    (he : Even (X ∪ Y).card) (hn : 274 ≤ (X ∪ Y).card) :
    V.card = (X ∪ Y).card+1 ∧ 5 ∣ V.card ∧
      ∃ e ∈ V, e ∉ Signed.diagonal (X ∪ Y) ∧
        coords (translate e⁻¹ (V \ samePairs X Y)) = (roots 5).erase 1 := by
  have eq := h.balance he
  obtain ⟨hc,hd⟩ := h.dense_four eq hn
  have hv := card_le_card h.sub
  have ho := odd_subgroup h.group h.neg
  have hl : (X ∪ Y).card < V.card := hv.lt_of_ne
    (fun e => (Nat.not_even_iff_odd.mpr ho) (e ▸ he))
  obtain ⟨e,he'⟩ := hc.extra hd hl
  have hem := (mem_sdiff.mp he').1
  have hes := (mem_sdiff.mp he').2
  have hev := TwoAtom.prod_sub h.group ((subset_union_left ..).trans h.sub)
    ((subset_union_right ..).trans h.sub) hem
  have hj := (h.near eq.symm.le).2.2.1
  have hi : insert e (Signed.diagonal (X ∪ Y)) ⊆ otherPairs X Y :=
    insert_subset (mem_union_left _ hem) (subset_union_right ..)
  have hs := card_le_card hi
  rw [card_insert_of_notMem hes,h.size] at hs
  have hj' := eq_of_subset_of_card_le hi (by rw [card_insert_of_notMem hes,h.size]; exact hj)
  have htr := hc.labels (e := e) hd (by
    intro t ht ht'
    have : t ∈ otherPairs X Y := mem_union_left _ ht
    rw [← hj'] at this
    exact (mem_insert.mp this).resolve_right ht')
  let S := translate e⁻¹ (V \ samePairs X Y)
  have hS : S.card = (V \ samePairs X Y).card := card_translate ..
  have ht := card_sdiff_add_card_inter V (samePairs X Y)
  have hi' : (V ∩ samePairs X Y).card ≤ (samePairs X Y).card := card_le_card inter_subset_right
  have hb := h.bound
  have hs4 : 4 ≤ S.card := by omega
  have hc4 : S.card = 4 := htr.card hs4
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
  have hwv : w ∈ V := by
    obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp hw
    exact h.group.mul_mem (h.group.inv_mem hev) (mem_sdiff.mp hx).1
  have hw1 : w ≠ 1 := fun e' => htr.no_one hs4 (e' ▸ hw)
  have hdv := orderOf_dvd_of_pow_eq_one (TwoAtom.power_card h.group hwv)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [orderOf_eq_prime (htr.fifth hs4 hw) hw1] at hdv
  refine ⟨by omega,hdv,e,hev,hes,eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨fun hx => htr.no_one hs4 ((Units.ext hx : u = 1) ▸ hu),
      (mem_roots (by decide : 0 < 5)).mpr (congrArg Units.val (htr.fifth hs4 hu))⟩
  rw [card_coords,card_erase_of_mem (one_mem_roots (by decide : 0 < 5)),
    card_roots (by decide : 0 < 5),card_translate]
  omega

theorem finite_at_four (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hu : UnitSet (coords A)) (hm : (total A).card+2 ≤ 2*A.card)
    (hmiss : (missing A).Nonempty) :
    ∃ V X Y : Finset ℂˣ, PairData V X Y 0 ∧ (X ∪ Y).card = A.card ∧
      (Signed.diagonal A * Signed.diagonal A).card ≤ V.card := by
  obtain ⟨H,F,hf⟩ := signed_map hu h1
  have hi : A*A ⊆ Signed.ambient (-1 : ℂˣ) A := subset_union_left ..
  have hc : (A.image F).card = A.card :=
    card_image_of_injOn (hf.inj.mono (coe_subset.mpr ((subset_mul_left A h1).trans hi)))
  have ho : 1 ∈ A.image F := mem_image.mpr ⟨_,h1,hf.one⟩
  have hmiss' : (missing (A.image F)).Nonempty := by
    obtain ⟨d,hd⟩ := hmiss
    obtain ⟨u,hu',rfl⟩ := exists_square_of_missing hd
    have hs := mem_image_of_mem F hu'
    refine ⟨_,mem_sdiff.mpr ⟨mul_mem_mul hs hs,?_⟩⟩
    intro h
    obtain ⟨y,hy,hy'⟩ := mem_image.mp (hf.bound.1 h)
    have eq := hf.inj (hi (restricted_subset _ hy)) (hi (mul_mem_mul hu' hu'))
      (hy'.trans (hf.mul _ hu' _ hu').symm)
    exact (mem_sdiff.mp hd).2 (eq ▸ hy)
  obtain ⟨V,X,Y,hp,hf'⟩ := finite_fold (k := 0) (hf.free ha h1) ho
    (by have := hf.bound.2; omega) hmiss' hf.group hf.sub
  refine ⟨V,X,Y,hp,hf'.size.trans hc,?_⟩
  have hm' : (Signed.ambient (-1 : ℂˣ) A).image F ⊆
      Signed.ambient (-1 : ℂˣ) (A.image F) := by
    have prod (z) (hz : z ∈ A*A) : F z ∈ A.image F * A.image F := by
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      rw [hf.mul x hx y hy]
      exact mul_mem_mul (mem_image_of_mem F hx) (mem_image_of_mem F hy)
    intro u hu'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu'
    rcases mem_union.mp hv with h|h
    · exact mem_union_left _ (prod _ h)
    obtain ⟨z,hz,rfl⟩ := mem_translate_iff.mp h
    rw [neg_one_mul,hf.neg _ hz]
    exact mem_union_right _ (mem_translate_iff.mpr ⟨_,prod _ hz,neg_one_mul _⟩)
  have hc' := card_le_card hm'
  rw [card_image_of_injOn hf.inj,Signed.ambient_card sign,Signed.ambient_card sign] at hc'
  have := card_le_card (TwoAtom.prod_sub hp.group hf'.odd.small hf'.odd.small)
  omega

/-- When the finite model has density above two thirds, the original
set already folds into an actual odd-order subgroup of the circle. -/
theorem recover_fold (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hm : (total A).card+2 ≤ 2*A.card) (hmiss : (missing A).Nonempty)
    (hsmall : 2*(Signed.diagonal A * Signed.diagonal A).card < 3*A.card) :
    ∃ V X Y : Finset ℂˣ, PairData V X Y 0 ∧ Folded V A X Y := by
  have hd := (from_free ha).diagonal_card sign
  have h1' : 1 ∈ Signed.diagonal A := mem_image.mpr ⟨1,h1,one_mul _⟩
  have hg := Signed.subgroup_of_small h1' (by omega)
  have hs : IsFiniteSubgroup (Signed.ambient (-1 : ℂˣ) A) := by
    refine ⟨(Signed.mem_ambient sign).mpr (by rw [one_mul]; exact hg.one_mem), ?_, ?_⟩
    · intro x y hx hy
      rw [Signed.mem_ambient sign,mul_mul_mul_comm]
      exact hg.mul_mem ((Signed.mem_ambient sign).mp hx) ((Signed.mem_ambient sign).mp hy)
    intro x hx
    rw [Signed.mem_ambient sign,← mul_inv_rev]
    exact hg.inv_mem ((Signed.mem_ambient sign).mp hx)
  exact finite_fold ha h1 (by omega) hmiss hs ((subset_mul_left _ h1).trans (subset_union_left ..))

theorem five_of_missing (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hu : UnitSet (coords A)) (hm : (total A).card+2 ≤ 2*A.card)
    (he : Even A.card) (hn : 274 ≤ A.card) (hmiss : (missing A).Nonempty) :
    5 ∣ A.card+1 := by
  obtain ⟨V,X,Y,hp,hs,_⟩ := finite_at_four ha h1 hu hm hmiss
  obtain ⟨hv,hv',_⟩ := hp.fifth_group (by rwa [hs]) (by omega)
  rwa [hv,hs] at hv'

theorem rim_four (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hu : UnitSet (coords A)) (hn : 274 ≤ A.card)
    (hm : width A + 2 = 2*A.card) (he : Even A.card) : 5 ∣ A.card+1 := by
  by_cases hf : A*A ⊆ restricted A
  · have ho := odd_full h1 ha hu (by omega) (Subset.antisymm hf (restricted_subset A))
    rw [Nat.odd_iff] at ho
    omega
  exact five_of_missing ha h1 hu (by rw [total_card hu]; omega) he hn (sdiff_nonempty.mpr hf)

end Phase

/-- The centred case requires only 275 points. -/
theorem centred_four_necessary {P : Finset ℂ} {p : ℂ} (hg : General P)
    (hp : p ∈ P) (he : CentredEllipse P p)
    (hn : 275 ≤ P.card) (hm : (lines P).card + 4 = 2*P.card) :
    Even P.card ∨ 5 ∣ P.card := by
  obtain ⟨F,B,_,heq,hc,h1,hu⟩ := he.normal hp (by omega)
  have hg' := hg.image_affine F
  rw [heq] at hg'
  have hl := card_codes_affine F P
  rw [heq, ← card_lines P] at hl
  obtain ⟨A,rfl⟩ := exists_lift hu
  rw [card_coords] at hc
  rw [Nat.even_iff]
  by_cases h : P.card % 2 = 0
  · exact Or.inl h
  have hv := Phase.rim_four (hg'.antipodeFree hu) (mem_coords.mp h1) hu
    (by omega) (by unfold Phase.width; omega) (by rw [Nat.even_iff]; omega)
  exact Or.inr (by rwa [show P.card = A.card+1 by omega])

end Directions
