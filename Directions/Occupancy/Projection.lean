module

public import Directions.Occupancy.Mixed

/-!
# A single odd group after squaring

For an antipode-free set A write D for its squares and E for its
off-diagonal products. The signed direction set is E ∪ -D.
A bound on the number of missing squares allows a one-atom reduction.
The other possibilities are excluded by the mixed partition argument.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Signed

variable {A V : Finset ℂˣ}

theorem ambient_total (A : Finset ℂˣ) :
    ambient (-1 : ℂˣ) A ⊆ total A ∪ translate (-1 : ℂˣ) (total A) := by
  have ha : A*A ⊆ total A ∪ translate (-1 : ℂˣ) (total A) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
    by_cases h : x = y
    · subst y
      exact mem_union_right _ (mem_translate_iff.mpr
        ⟨_,mem_union_right _ (radial_mem hx),by simp⟩)
    exact mem_union_left _ (mem_union_left _ (mul_mem_restricted hx hy h))
  refine union_subset ha ?_
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_translate_iff.mp hz
  rcases mem_union.mp (ha hw) with h|h
  · exact mem_union_right _ (mem_translate h)
  obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp h
  exact mem_union_left _ (by simpa using hx)

theorem projection_bound (ha : AntipodeFree (coords A)) :
    2*(Signed.diagonal A * Signed.diagonal A).card + A.card ≤
      2*(total A).card + (missing A).card := by
  have hs : Signed.diagonal A \ missing A ⊆ total A ∩ translate (-1 : ℂˣ) (total A) := by
    intro z hz
    obtain ⟨h,hn⟩ := mem_sdiff.mp hz
    have he : z ∈ restricted A := by
      by_contra h'
      exact hn (mem_sdiff.mpr ⟨diagonal_sub _ h,h'⟩)
    refine mem_inter.mpr ⟨mem_union_left _ he,?_⟩
    exact mem_translate_iff.mpr ⟨_,mem_union_right _ (mem_translate h),by simp⟩
  have hb := card_le_card (ambient_total A)
  rw [ambient_card sign] at hb
  have ht := card_union_add_card_inter (total A) (translate (-1 : ℂˣ) (total A))
  rw [card_translate] at ht
  have hc := card_le_card hs
  have hle := card_le_card (show Signed.diagonal A ⊆
      (Signed.diagonal A \ missing A) ∪ missing A from by intro x hx; simp; tauto)
  rw [(from_free ha).diagonal_card sign] at hle
  have := card_union_le (Signed.diagonal A \ missing A) (missing A)
  omega

structure OddGroup (A V : Finset ℂˣ) : Prop where
  group : IsFiniteSubgroup V
  small : Signed.diagonal A ⊆ V
  odd : (-1 : ℂˣ) ∉ V

theorem one_odd_group (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hm : (total A).card+3 ≤ 2*A.card) (hmiss : (missing A).Nonempty)
    (hk : 3*(missing A).card ≤ A.card) :
    ∃ V, OddGroup A V ∧ Signed.diagonal A * Signed.diagonal A = V := by
  have h1' : 1 ∈ Signed.diagonal A := mem_image.mpr ⟨1,h1,one_mul _⟩
  have hd := (from_free ha).diagonal_card sign
  have hl := projection_bound ha
  obtain ⟨H,hh,h|⟨g,hg,hn,hn',hs,_⟩⟩ := small_product h1' (by omega)
  · obtain ⟨hs,hc⟩ := h
    have he : Signed.diagonal A * Signed.diagonal A = H := by
      refine Subset.antisymm (TwoAtom.prod_sub hh hs hs) ?_
      exact (dense_one square_bound_units hh hs hc).symm.subset.trans (restricted_subset _)
    exact ⟨H,⟨hh,hs,fun hneg => split_even ha hm hmiss h1 hh he hneg⟩,he⟩
  exact (split_square ha hm hmiss h1 hh hg hn hn' hs).elim

theorem OddGroup.free (hv : OddGroup A V) : Free (-1 : ℂˣ) V := by
  intro x hx hn
  have := hv.group.mul_mem hn (hv.group.inv_mem hx)
  rw [mul_inv_cancel_right] at this
  exact hv.odd this

theorem OddGroup.inj (hv : OddGroup A V) {x y : ℂˣ}
    (hx : x ∈ V) (hy : y ∈ V) (he : x*x = y*y) : x = y :=
  (sign.roots _ _ he).resolve_right (fun h => hv.free _ hy (h ▸ hx))

theorem OddGroup.diagonal (hv : OddGroup A V) : Signed.diagonal V = V :=
  eq_of_subset_of_card_le ((diagonal_sub _).trans hv.group.mul_self.subset)
    (hv.free.diagonal_card sign).ge

theorem OddGroup.cover (hv : OddGroup A V) {x : ℂˣ} (hx : x ∈ A) : x ∈ V ∨ -x ∈ V := by
  have h : x*x ∈ Signed.diagonal V :=
    hv.diagonal.symm.subset (hv.small (mem_image_of_mem (fun y => y*y) hx))
  obtain ⟨v,hv',he⟩ := mem_image.mp h
  rcases sign.roots _ _ he with he|he
  · exact Or.inl (he ▸ hv')
  rw [neg_one_mul] at he
  exact Or.inr (he ▸ hv')

end Phase

end Directions
