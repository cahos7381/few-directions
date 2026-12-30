module

public import Lift30.Background.Structure.StableMarked

/-!
# Prescribing full and partial deletions of antipodal pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Trim

variable {U S I J : Finset ℂ} {m l b : ℕ}

theorem free_selection (hn : 0 ∉ S) (hm : 2*m ≤ S.card) :
    ∃ I ⊆ S, AntipodeFree I ∧ I.card = m := by
  have := pairs_card S
  obtain ⟨I,hI,hi,hc⟩ := representatives S (show m ≤ (S.image symmetry).card by omega)
  refine ⟨I,hI,?_,hc⟩
  intro x hx hy
  have ht := hi hy hx (neg_sq x)
  exact hn (neg_eq_self.mp ht ▸ hI hx)

theorem cut_identity (hu : SymmetricAtZero U) (hi : AntipodeFree I) (hj : J ⊆ I) :
    both (U \ (I ∪ negs J)) = U \ both J := by
  ext x
  have hx : -x ∈ U ↔ x ∈ U := ⟨fun h => by simpa using hu _ h,hu x⟩
  rw [mem_both,mem_sdiff,mem_sdiff,mem_sdiff,hx,mem_union,mem_union,mem_negs,mem_negs,
    mem_both,neg_neg]
  specialize hi x
  have h₁ : x ∈ J → x ∈ I := fun h => hj h
  have h₂ : -x ∈ J → -x ∈ I := fun h => hj h
  tauto

theorem cut_sizes (hu : SymmetricAtZero U) (hs : I ⊆ U)
    (hi : AntipodeFree I) (hj : J ⊆ I) (hb : I.card = J.card+b) :
    (U \ (I ∪ negs J)).card+2*J.card+b = U.card ∧
    imbalance (U \ (I ∪ negs J)) = b := by
  have hd : Disjoint I (negs J) := disjoint_left.mpr fun x hx hy => hi x hx (hj (mem_negs.mp hy))
  have hs' : negs J ⊆ U := image_subset_iff.mpr (fun x hx => hu x (hs (hj hx)))
  have hc := card_sdiff_add_card_eq_card (union_subset hs hs')
  rw [card_union_of_disjoint hd,negs_size] at hc
  have hd' := hd.mono_left hj
  have hf := card_sdiff_add_card_eq_card (union_subset (hj.trans hs) hs')
  rw [card_union_of_disjoint hd',negs_size] at hf
  rw [imbalance,cut_identity hu hi hj,both]
  omega

theorem regular_cut (hm : l+b+1 ≤ m) :
    ∃ A, OneLayer A (4*m) ∧ roots (2*m) ⊆ A ∧ A.card+2*l+b = 4*m ∧ imbalance A = b := by
  have ht : 0 < 2*m := by omega
  have hh : 0 < 4*m := by omega
  let U := roots (4*m)
  let S := U \ roots (2*m)
  have hs : roots (2*m) ⊆ U := by
    unfold U
    rw [show 4*m = 2*(2*m) by omega]
    exact fun _ hx => twice_root ht hx
  have he : Even (4*m) := by rw [Nat.even_iff];omega
  have hu : SymmetricAtZero U := fun _ hx => Moving.neg_root hh he hx
  have hsym : SymmetricAtZero S := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hu _ hx,fun h => hn (by
      simpa only [neg_neg] using Moving.neg_root ht (even_two_mul m) h)⟩
  have hn : 0 ∉ S := fun h => unit_ne (roots_unit hh (mem_sdiff.mp h).1) rfl
  have hc : S.card = 2*m := by
    rw [show S = U \ roots (2*m) from rfl,card_sdiff_of_subset hs,card_roots ht]
    unfold U
    rw [card_roots hh];omega
  obtain ⟨I,hI,hi,hi'⟩ := free_selection hn (show 2*(l+b) ≤ S.card by omega)
  obtain ⟨J,hJ,hj⟩ := exists_subset_card_eq (show l ≤ I.card by omega)
  have ht' : I ∪ negs J ⊆ S := union_subset hI
    (image_subset_iff.mpr (fun _ hx => hsym _ (hI (hJ hx))))
  obtain ⟨ha,hb⟩ := cut_sizes (I := I) hu (hI.trans sdiff_subset) hi hJ
    (show I.card = J.card+b by omega)
  have hU : U.card = 4*m := card_roots hh
  refine ⟨U \ (I ∪ negs J),OneLayer.of_dense hh sdiff_subset (by omega),?_,by omega,hb⟩
  intro x hx
  exact mem_sdiff.mpr ⟨hs hx,fun h => (mem_sdiff.mp (ht' h)).2 hx⟩

theorem paired_cut {k : ℕ} (hm : l+b+k+3 ≤ m) :
    ∃ A P, OneLayer A (4*m) ∧ A.card+2*l+b = 4*m ∧ imbalance A = b ∧
      Exact P A (A.card+2*k) (2*k) (4*m+k*A.card+k*b+k^2) ∧
      Marked (insert 0 P) A (A.card+2*k+1) (2*k+1) (4*m+k*A.card+k*b+k^2) := by
  obtain ⟨A,ha,hr,hc,hb⟩ := regular_cut (show l+b+1 ≤ m by omega)
  have hh : 0 < 4*m := by omega
  have he : Even (4*m) := by rw [Nat.even_iff];omega
  obtain ⟨P,g⟩ := grown (A := A) (fun _ hx => roots_unit hh (ha.sub hx)) k
  refine ⟨A,P,ha,hc,hb,?_,?_⟩
  · rw [← hb]
    exact g.exact hh ha (by omega : 3 ≤ 2*m) hr (by omega)
  rw [← hb]
  exact g.marked hh he ha (by omega : 3 ≤ 2*m) hr (by omega)

end LinearBound

end Directions
