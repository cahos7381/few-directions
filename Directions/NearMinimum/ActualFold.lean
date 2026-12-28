module

public import Directions.NearMinimum.PaintInverse

/-!
# Recovering an actual colouring of the punctured root group

The transfer is first used to bound the size of the product set of
squares. Applying the small-product lemma in the original circle then
recovers the original vertices, including the signs.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Phase

open scoped Pointwise
open Pentagon

variable {V A X Y : Finset ℂˣ} {w u : ℂˣ} {n : ℕ}

theorem actual_odd (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hu : UnitSet (coords A)) (hn : 274 ≤ A.card)
    (hm : width A + 2 = 2*A.card) (he : Even A.card) :
    ∃ V X Y : Finset ℂˣ, PairData V X Y 0 ∧ Folded V A X Y := by
  have miss : (missing A).Nonempty := by
    rw [missing,sdiff_nonempty]
    intro hf
    have ho := odd_full h1 ha hu (by omega) (Subset.antisymm hf (restricted_subset A))
    rw [Nat.odd_iff] at ho
    omega
  have ht : (total A).card+2 ≤ 2*A.card := by rw [total_card hu]; omega
  obtain ⟨V,X,Y,hp,hs,hc⟩ := finite_at_four ha h1 hu ht miss
  have hv := (hp.fifth_group (by rwa [hs]) (by omega)).1
  exact recover_fold ha h1 ht miss (by omega)

theorem Folded.hole (h : Folded V A X Y) (he : Even A.card) (hn : 274 ≤ A.card)
    (hp : PairData V X Y 0) :
    V.card = A.card+1 ∧ 5 ∣ V.card ∧
      ∃ w ∈ V, coords (translate w⁻¹ (X ∪ Y)) = puncture V.card ∧
        coords (translate (w*w)⁻¹ (V \ samePairs X Y)) = puncture 5 := by
  obtain ⟨hv,hd,e,hev,hen,heq⟩ := hp.fifth_group (by rwa [h.size]) (by rwa [h.size])
  have hs := h.size
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (show e ∈ Signed.diagonal V from
    h.odd.diagonal.symm.subset hev)
  have hw' : w ∉ X ∪ Y := fun hx => hen (mem_image_of_mem (fun z => z*z) hx)
  refine ⟨by omega,hd,w,hw,?_,heq⟩
  refine eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv',rfl⟩ := mem_translate_iff.mp hu
    refine mem_erase.mpr ⟨?_,?_⟩
    · intro h'
      have h'' : w⁻¹*v = 1 := Units.ext h'
      exact hw' ((inv_mul_eq_one.mp h'').symm ▸ hv')
    rw [← hp.group.coords_eq_roots,mem_coords]
    exact hp.group.mul_mem (hp.group.inv_mem hw) (hp.sub hv')
  rw [card_puncture (by omega),card_coords,card_translate]
  omega

/-- Read the original sign over a root after moving the hole to one. -/
def paintAt (w : ℂˣ) (X : Finset ℂˣ) (z : ℂ) : Bool :=
  decide (z ∈ coords (translate w⁻¹ X))

theorem paintAt_eq : paintAt w X (↑(w⁻¹*u) : ℂ) = true ↔ u ∈ X := by
  rw [paintAt,decide_eq_true_eq,mem_coords,mem_translate_self]

theorem exists_preimage (hh : coords (translate w⁻¹ (X ∪ Y)) = puncture n)
    {x : ℂ} (hx : x ∈ puncture n) :
    ∃ u ∈ X ∪ Y, (↑(w⁻¹*u) : ℂ) = x := by
  rw [← hh] at hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_translate_iff.mp ha
  exact ⟨u,hu,rfl⟩

theorem puncture_blocks
    (hh : coords (translate w⁻¹ (X ∪ Y)) = puncture n)
    (hs : coords (translate (w*w)⁻¹ (V \ samePairs X Y)) = puncture 5) :
    Blocks n (paintAt w X) := by
  intro x hx y hy hne hz he
  obtain ⟨a,ha,rfl⟩ := exists_preimage hh hx
  obtain ⟨b,hb,rfl⟩ := exists_preimage hh hy
  have hab : a ≠ b := fun h' => hne (by rw [h'])
  have he' : a ∈ X ↔ b ∈ X := by rw [← paintAt_eq (w := w),← paintAt_eq (w := w) (u := b),he]
  have hs' : a*b ∈ samePairs X Y := by
    by_cases hX : a ∈ X
    · exact mem_union_left _ (mul_mem_restricted hX (he'.mp hX) hab)
    exact mem_union_right _ (mul_mem_restricted ((mem_union.mp ha).resolve_left hX)
      ((mem_union.mp hb).resolve_left (he'.not.mp hX)) hab)
  rw [← hs,← Units.val_mul,mul_mul_mul_comm,← mul_inv,mem_coords,mem_translate_self] at hz
  exact (mem_sdiff.mp hz).2 hs'

def normalize (w : ℂˣ) := multiplyBy (↑w⁻¹ : ℂ) (Units.ne_zero _)

theorem Folded.shell (h : Folded V A X Y) (ho : Odd n)
    (hh : coords (translate w⁻¹ (X ∪ Y)) = puncture n) :
    (coords A).image (normalize w) = Pentagon.shell n (paintAt w X) := by
  apply Eq.symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,rfl⟩ := exists_preimage hh hx
    unfold pick
    split
    next ht =>
      have hp := (h.mem_plus.mp (paintAt_eq.mp ht)).1
      exact mem_image.mpr ⟨_,mem_coords.mpr hp,rfl⟩
    next ht =>
      have hm := (h.mem_minus.mp ((mem_union.mp hu).resolve_left (paintAt_eq.not.mp ht))).1
      refine mem_image.mpr ⟨_,mem_coords.mpr hm,?_⟩
      change (↑(w⁻¹) : ℂ) * ↑(-u) = -↑(w⁻¹*u)
      simp
  rw [card_image_of_injective _ (normalize w).injective,card_coords,← h.size]
  unfold Pentagon.shell
  rw [card_image_of_injOn,← hh,card_coords,card_translate]
  intro x hx y hy he
  exact pick_inj ho hx hy (f := paintAt w X) (by rw [he])

end Phase

end Directions
