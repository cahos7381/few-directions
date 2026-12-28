module

public import Directions.NearMinimum.OuterHalf

/-!
# Directions of a punctured polygon with opposite poles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trim

open Chord

variable {A S : Finset ℂ} {p x t : ℂ} {h : ℕ}

def negs (A : Finset ℂ) := A.image (-·)
def both (A : Finset ℂ) := A ∪ negs A
def figure (A : Finset ℂ) (p : ℂ) := insert (-p) (insert p A)

theorem mem_negs : x ∈ negs A ↔ -x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rwa [neg_neg]
  exact fun h => mem_image.mpr ⟨-x,h,neg_neg _⟩

theorem mem_both : x ∈ both A ↔ x ∈ A ∨ -x ∈ A := by rw [both,mem_union,mem_negs]

theorem negs_size (A : Finset ℂ) : (negs A).card = A.card :=
  card_image_of_injective A neg_injective

theorem symmetric (A : Finset ℂ) (x : ℂ) : -x ∈ both A ↔ x ∈ both A := by
  rw [mem_both,neg_neg,or_comm,mem_both]

theorem double (hh : 0 < h) (he : Even h) (hs : A ⊆ roots h) : both A ⊆ roots h := by
  intro x hx
  rcases mem_both.mp hx with h|h
  · exact hs h
  simpa using Moving.neg_root hh he (hs h)

theorem old (hh : 0 < h) (he : Even h) (ha : OneLayer A h) : codes A = roots h := by
  rw [ha.dirs,←neg_roots]
  exact eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ hx => Moving.neg_root hh he hx))
    (card_image_of_injective _ neg_injective).ge

theorem mem : x ∈ figure A p ↔ x = -p ∨ x = p ∨ x ∈ A := by
  simp only [figure,mem_insert]

theorem sub (A : Finset ℂ) (p : ℂ) : A ⊆ figure A p :=
  fun _ hx => mem.mpr (Or.inr (Or.inr hx))

theorem plus (A : Finset ℂ) (p : ℂ) : p ∈ figure A p := mem.mpr (Or.inr (Or.inl rfl))
theorem minus (A : Finset ℂ) (p : ℂ) : -p ∈ figure A p := mem.mpr (Or.inl rfl)

theorem parent (p : ℂ) (hs : A ⊆ roots h) : figure A p ⊆ Twin.config h p :=
  insert_subset_insert _ (insert_subset_insert _ hs)

theorem pole_out (hu : Phase.UnitSet A) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    -p ∉ insert p A := by
  intro h
  rcases mem_insert.mp h with e|h
  · exact hp (neg_eq_self.mp e)
  exact ho (by rw [←norm_neg];exact hu _ h)

theorem size (hu : Phase.UnitSet A) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (figure A p).card = A.card+2 := by
  rw [figure,card_insert_of_notMem (pole_out hu hp ho),
    card_insert_of_notMem (fun h => ho (hu _ h) : p ∉ A)]

theorem directions (hu : Phase.UnitSet A) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    codes (figure A p) = insert (code p) (codes A ∪ (both A).image (fan p)) := by
  apply Subset.antisymm
  · rw [figure,codes_insert (pole_out hu hp ho),codes_insert (fun h => ho (hu _ h) : p ∉ A)]
    refine union_subset (Subset.trans (union_subset_union (Subset.refl _) (image_mono _
      (subset_union_left (s₁ := A) (s₂ := negs A)))) (subset_insert ..)) ?_
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    rcases mem_insert.mp hx with rfl|hx
    · rw [fan,code_sub_swap,pole_code hp]
      exact mem_insert_self ..
    rw [←Filling.neg_fan]
    exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _
      (mem_both.mpr (Or.inr (by rwa [neg_neg])))))
  apply insert_subset
  · rw [←pole_code hp]
    exact code_sub_mem (minus _ _) (plus _ _) (fun e => hp (neg_eq_self.mp e))
  apply union_subset (codes_mono (sub _ _))
  apply image_subset_iff.mpr
  intro y hy
  have hv := mem_both.mp hy
  have hunit : ‖y‖ = 1 :=
    hv.elim (hu y) (fun h => by rw [←norm_neg];exact hu _ h)
  exact Hidden.cover_fan (plus _ _) (minus _ _) ho hunit (hv.imp (sub _ _ ·) (sub _ _ ·))


theorem lost (hh : 4 ≤ h) (he : Even h) (ha : OneLayer A h)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hg : General (Twin.config h p))
    (hf : ∀ x ∈ roots h \ both A, fan p x ∉ codes (roots h)) :
    (lines (figure A p)).card + (roots h \ both A).card = (lines (Twin.config h p)).card := by
  have h0 : 0 < h := by omega
  have hU : Phase.UnitSet (roots h) := fun _ hx => roots_unit h0 hx
  have hu : Phase.UnitSet A := fun _ hx => hU _ (ha.sub hx)
  have hR := OneLayer.of_dense h0 (Subset.refl (roots h)) (by rw [card_roots h0];omega)
  have heq := ha.dirs.trans hR.dirs.symm
  have hs := double h0 he ha.sub
  have hi := hg.fan_injective Twin.pos_mem Twin.sub (fun h => ho (hU _ h))
  let D := roots h \ both A
  have hd : Disjoint (codes (figure A p)) (D.image (fan p)) := by
    rw [directions hu hp ho,heq]
    apply disjoint_left.mpr
    intro d hd he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp hd with h|h
    · exact axis_distinct hg Twin.pos_mem Twin.neg_mem hp (Twin.sub hx') (hU _ hx') ho h
    obtain ⟨y,hy,hy'⟩ := mem_image.mp ((mem_union.mp h).resolve_left (hf _ hx))
    exact hn (hi (hs hy) hx' hy' ▸ hy)
  have hfull : codes (Twin.config h p) = codes (figure A p) ∪ D.image (fan p) := by
    rw [Moving.pair_codes h0 he hp ho,codes_insert (fun h => ho (hU _ h) : p ∉ roots h),
      directions hu hp ho,heq,insert_union,union_assoc,←image_union,
      union_sdiff_of_subset hs]
  rw [card_lines,card_lines,hfull,card_union_of_disjoint hd,
    card_image_of_injOn (hi.mono (coe_subset.mpr sdiff_subset))]

end Trim

end Directions
