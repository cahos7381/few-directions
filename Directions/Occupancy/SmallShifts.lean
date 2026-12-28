module

public import Directions.Occupancy.OddCosets

/-!
# Effective control of diagonal products by a small translation

Each point whose square is missed must have one of two specified
neighbours outside the set. A two-atom argument supplies a translation
with a small boundary or a large subgroup of small expansion.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace TwoAtom

variable {G : Type*} [CommGroup G] [DecidableEq G] {V J X Y : Finset G}

theorem Sidon.union_lower (hs : Sidon V J) (hx : X ⊆ V) :
    2*X.card*J.card + X.card ≤ 2*(X*J).card + X.card^2 := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert t X ht ih =>
    have hx' : X ⊆ V := (subset_insert ..).trans hx
    have ht' := hx (mem_insert_self t X)
    have sub : translate t J ∩ (X*J) ⊆
        X.biUnion (fun x => translate t J ∩ translate x J) := by
      intro z hz
      obtain ⟨h,h'⟩ := mem_inter.mp hz
      obtain ⟨x,hx'',y,hy,rfl⟩ := mem_mul.mp h'
      exact mem_biUnion.mpr ⟨x,hx'',mem_inter.mpr ⟨h,mem_translate hy⟩⟩
    have hc := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1
      (fun x h => hs t ht' x (hx' h) (fun e => ht (e.symm ▸ h))))
    have he : translate t J ∪ (X*J) ⊆ insert t X * J :=
      union_subset (translate_subset_mul (mem_insert_self ..))
        (mul_subset_mul (subset_insert ..) (Subset.refl _))
    have hn := card_le_card he
    have he' := card_union_add_card_inter (translate t J) (X*J)
    rw [card_translate] at he'
    rw [card_insert_of_notMem ht]
    have := ih hx'
    nlinarith only [hc,hn,he',this]

theorem Sidon.numeric {b : ℕ} (hs : Sidon V J) (hx : X ⊆ V) (hn : 73+64*b ≤ X.card)
    (hl : (X*J).card ≤ X.card+J.card+b) : 6*(J.card+b) ≤ X.card+1 := by
  obtain ⟨T,_,ht,hc⟩ := exists_subsuperset_card_eq (empty_subset X)
    (show (∅ : Finset G).card ≤ 12 from Nat.zero_le _) (by omega : 12 ≤ X.card)
  have hh := hs.union_lower (ht.trans hx)
  rw [hc] at hh
  have hh' := card_le_card (mul_subset_mul ht (Subset.refl J))
  by_cases h : X.card ≤ 76 <;> omega

theorem small_witness {b : ℕ} (hv : IsFiniteSubgroup V) (hx : X ⊆ V) (hne : X.Nonempty)
    (had : Valid V X Y) (hl : (X*Y).card ≤ X.card+Y.card+b) :
    ∃ J, J ⊆ V ∧ ¬ V ⊆ J ∧ 1 ∈ J ∧ 2 ≤ J.card ∧
      (X*J).card ≤ X.card+J.card+b ∧ (IsFiniteSubgroup J ∨ Sidon V J) := by
  obtain ⟨x,hx'⟩ := hne
  let A := translate x⁻¹ X
  have h1 : 1 ∈ A := mem_translate_iff.mpr ⟨x,hx',inv_mul_cancel _⟩
  have ha : A ⊆ V := (translate_subset_mul (hv.inv_mem (hx hx'))).trans
    (prod_sub hv (Subset.refl _) hx)
  have hs (T : Finset G) : (A*T).card = (X*T).card := by
    unfold A
    rw [← translate_mul,card_translate]
  have hy : Valid V A Y := ⟨had.big,had.sub,by rw [hs]; exact had.ext⟩
  obtain ⟨J,hj,ho⟩ := normalized hv h1 hy
  have hc := hj.least Y hy
  rw [hs,hs] at hc
  exact ⟨J,hj.sub,hj.toValid.proper h1,ho,hj.big,by omega,
    hj.subgroup_or_sidon hv ha ho⟩

end TwoAtom

namespace Phase

variable {V X H : Finset ℂˣ} {x : ℂˣ}

def owners (X : Finset ℂˣ) := X.filter fun x => x*x ∉ restricted X

theorem mem_owners : x ∈ owners X ↔ x ∈ X ∧ x*x ∉ restricted X := mem_filter

theorem owners_sub : owners X ⊆ X := filter_subset ..

theorem missing_from_owners (X : Finset ℂˣ) : missing X = Signed.diagonal (owners X) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := exists_square_of_missing hz
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hx,(mem_sdiff.mp hz).2⟩,rfl⟩
  intro hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hn⟩ := mem_owners.mp hx
  exact mem_sdiff.mpr ⟨mul_mem_mul hx hx,hn⟩

theorem owners_shift {b : ℕ} (h : H ⊆ V) (ho : (-1 : ℂˣ) ∉ V) (h1 : 1 ∈ H)
    (hb : 2 ≤ H.card) (hc : (X*H).card ≤ X.card + H.card + b) :
    (owners X).card ≤ 2*(H.card+b) := by
  obtain ⟨d,hd,hn⟩ := exists_mem_ne hb (1 : ℂˣ)
  have hne : d ≠ d⁻¹ := by
    intro he
    have hs : d*d = 1*1 := by rw [mul_one,← mul_inv_cancel d]; exact congrArg (d * ·) he
    have := (sign.roots _ _ hs).resolve_left hn
    rw [mul_one] at this
    exact ho (this ▸ h hd)
  let Y := translate d X
  have hs : owners X ⊆ (X \ Y) ∪ translate d⁻¹ (Y \ X) := by
    intro t ht
    obtain ⟨ht,hmiss⟩ := mem_owners.mp ht
    by_cases he : t ∈ Y
    · refine mem_union_right _ (mem_translate_iff.mpr ⟨d*t,
        mem_sdiff.mpr ⟨mem_translate ht,fun hm => hmiss ?_⟩,inv_mul_cancel_left ..⟩)
      have hh := mem_translate_inv.mp he
      exact mem_restricted.mpr ⟨_,hm,_,hh,(mul_left_injective t).ne hne,
        by rw [mul_mul_mul_comm,mul_inv_cancel,one_mul]⟩
    exact mem_union_left _ (mem_sdiff.mpr ⟨ht,he⟩)
  have hle := (card_le_card hs).trans (card_union_le ..)
  rw [card_translate] at hle
  have hsub : X ∪ Y ⊆ X*H :=
    union_subset (subset_mul_left X h1) (by rw [mul_comm X H]; exact translate_subset_mul hd)
  have hy : Y.card = X.card := card_translate .. 
  have := card_le_card hsub
  have := card_union_add_card_inter X Y
  have := card_sdiff_add_card_inter X Y
  have hw := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at hw
  omega

end Phase

end Directions
