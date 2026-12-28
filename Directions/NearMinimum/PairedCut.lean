module

public import Directions.NearMinimum.PairedFans

/-!
# Removing a prescribed number of opposite pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trim

variable {A B D H U V W : Finset ℂ} {x : ℂ} {h k : ℕ}

def separate (U : Finset ℂ) := ∀ x ∈ U, -x ∉ U

theorem pick (hA : 0 ∉ A) (hs : 2*k ≤ A.card) :
    ∃ U ⊆ A, U.card = k ∧ separate U := by
  induction k generalizing A with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp [separate]⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    let B := A \ ({x,-x} : Finset ℂ)
    have hs' := card_sdiff_add_card_inter A {x,-x}
    have hi := (card_le_card (inter_subset_right (s₁ := A) (s₂ := {x,-x}))).trans card_le_two
    have hb : 2*k ≤ B.card := by unfold B;omega
    have hsub : B ⊆ A := sdiff_subset
    obtain ⟨U,hu,hc,hd⟩ := ih (fun h => hA (hsub h)) hb
    have hn : x ∉ U := fun h => (mem_sdiff.mp (hu h)).2 (by simp)
    have hn' : -x ∉ U := fun h => (mem_sdiff.mp (hu h)).2 (by simp)
    refine ⟨insert x U,insert_subset hx (hu.trans hsub),by rw [card_insert_of_notMem hn,hc],?_⟩
    intro y hy hy'
    rcases mem_insert.mp hy with rfl|hy
    · rcases mem_insert.mp hy' with e|hy'
      · exact hA (neg_eq_self.mp e ▸ hx)
      exact hn' hy'
    rcases mem_insert.mp hy' with e|hy'
    · exact hn' ((neg_eq_iff_eq_neg.mp e) ▸ hy)
    exact hd _ hy hy'

theorem separate.disjoint (a : separate U) (hs : V ⊆ U) : Disjoint U (negs V) :=
  disjoint_left.mpr fun _ hx h => a _ hx (hs (mem_negs.mp h))

theorem separate.mono (a : separate U) (hs : V ⊆ U) : separate V :=
  fun _ hx h => a _ (hs hx) (hs h)

theorem separate.disjoint_union (a : separate U) (b : separate V)
    (h : ∀ x ∈ U, -x ∉ V) : separate (U ∪ V) := by
  intro x hx hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact a x hx hy
  · exact h x hx hy
  · exact h _ hy (by rwa [neg_neg])
  exact b x hx hy

theorem separate.size (a : separate V) : (both V).card = 2*V.card := by
  rw [both,card_union_of_disjoint (a.disjoint (Subset.refl _)),negs_size,two_mul]

def cut (h : ℕ) (U V : Finset ℂ) := roots h \ (U ∪ negs V)

theorem cut_size (hh : 0 < h) (he : Even h) (hs : U ⊆ roots h) (hv : V ⊆ U)
    (ha : separate U) : (cut h U V).card + (U.card+V.card) = h := by
  have hx : U ∪ negs V ⊆ roots h := by
    apply union_subset hs
    intro x hx
    simpa using Moving.neg_root hh he (hs (hv (mem_negs.mp hx)))
  have hc := card_sdiff_add_card_eq_card hx
  rw [card_roots hh,card_union_of_disjoint (ha.disjoint hv),negs_size] at hc
  exact hc

theorem cut_miss (hh : 0 < h) (he : Even h) (hs : U ⊆ roots h) (hv : V ⊆ U)
    (ha : separate U) : roots h \ both (cut h U V) = both V := by
  ext x
  rw [mem_sdiff,mem_both,mem_both,cut,mem_sdiff,mem_sdiff,mem_union,mem_union,mem_negs,
    mem_negs,neg_neg]
  constructor
  · rintro ⟨hx,h⟩
    by_contra! hn
    obtain ⟨hn₁,hn₂⟩ := hn
    have hx' := Moving.neg_root hh he hx
    have hu : x ∈ U := by tauto
    exact ha _ hu (by tauto)
  intro h'
  have hm := double hh he (hv.trans hs) (mem_both.mpr h')
  have hi := hv (x := x)
  have hj := hv (x := -x)
  tauto

end Trim

end Directions
