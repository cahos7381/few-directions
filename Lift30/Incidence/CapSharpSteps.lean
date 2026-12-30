/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpCenter

/-!
# One pair of exceptional points on a symmetric core

Unless adjoining this pair uses entirely fresh directions, the increment
in the number of directions drops by at least one.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {P Q C : Finset ℂ} {x : ℂ} {j k : ℕ}

theorem fresh_subset (h : Fresh P x) (hs : Q ⊆ P) : Fresh Q x :=
  ⟨fun hx => h.1 (hs hx), fun _ hx hu => h.2 _ (hs hx) (codes_mono hs hu)⟩

theorem add_codes (hs : SymmetricAtZero P) (hp : x ≠ 0) (hn : x ∉ P) :
    codes (insert (-x) (insert x P)) = codes P ∪ (insert 0 P).image (fan x) := by
  have hn' : -x ∉ insert x P := by
    intro h
    rcases mem_insert.mp h with h|h
    · exact hp (neg_eq_self.mp h)
    exact hn (by simpa using hs _ h)
  rw [codes_insert hn',codes_insert hn,image_insert,image_insert,opposite_axis hp]
  have hsub : P.image (fan (-x)) ⊆ P.image (fan x) := by
    intro d hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨-y,hs _ hy,Filling.neg_fan x y⟩
  ext d
  simp only [mem_union,mem_insert]
  exact ⟨fun h => h.elim (fun hh => hh.imp_right Or.inr)
    (fun hh => Or.inr (hh.imp_right (@hsub d))),by tauto⟩

theorem step (hs : SymmetricAtZero P) (hz : 0 ∉ P) (hp : x ≠ 0) (hn : x ∉ P) :
    (lines (insert (-x) (insert x P))).card ≤ (lines P).card + P.card + 1 ∧
    ((lines (insert (-x) (insert x P))).card = (lines P).card + P.card + 1 ↔
      Fresh (insert 0 P) x) := by
  let U := (insert 0 P).image (fan x)
  have hc : U.card ≤ P.card + 1 :=
    card_image_le.trans_eq (card_insert_of_notMem hz)
  have he : (lines (insert (-x) (insert x P))).card + (codes P ∩ U).card =
      (lines P).card + U.card := by
    rw [card_lines,card_lines,add_codes hs hp hn]
    exact card_union_add_card_inter (codes P) U
  refine ⟨by omega,?_,pair_count hs hz⟩
  intro h
  have hd : Disjoint (codes P) U := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))
  refine ⟨fun h => (mem_insert.mp h).elim hp hn,?_⟩
  intro y hy hh
  rw [center_codes hs hz] at hh
  exact disjoint_left.mp hd hh (mem_image_of_mem (fan x) hy)

def ceiling (C : Finset ℂ) (k : ℕ) := (lines C).card + k*C.card + k^2

theorem ceiling_step (C : Finset ℂ) (k : ℕ) :
    ceiling C (k+1) = ceiling C k + (C.card+2*k) + 1 := by
  unfold ceiling
  ring

structure Extended (C P : Finset ℂ) (k : ℕ) : Prop where
  core : SymmetricAtZero C
  general : General C
  symm : SymmetricAtZero P
  zero : 0 ∉ P
  sub : C ⊆ P
  card : P.card = C.card+2*k

theorem Extended.erase (h : Extended C P (k+1)) (hx : x ∈ P) (hc : x ∉ C) :
    ∃ Q, Extended C Q k ∧ x ∉ Q ∧ x ≠ 0 ∧ P = insert (-x) (insert x Q) := by
  let Q := (P.erase x).erase (-x)
  have hne : x ≠ 0 := fun he => h.zero (he ▸ hx)
  have hnx : -x ≠ x := fun he => hne (neg_eq_self.mp he)
  have hn : -x ∈ P.erase x := mem_erase.mpr ⟨hnx,h.symm x hx⟩
  have hem (z) : z ∈ Q ↔ z ≠ -x ∧ z ≠ x ∧ z ∈ P := by simp [Q]
  refine ⟨Q,⟨h.core,h.general,?_,?_,?_,?_⟩,fun ht => (hem x |>.mp ht).2.1 rfl,hne,?_⟩
  · intro z hz
    rw [hem] at hz ⊢
    exact ⟨neg_inj.not.mpr hz.2.1,fun he => hz.1 (neg_eq_iff_eq_neg.mp he),h.symm z hz.2.2⟩
  · intro hz
    exact h.zero ((hem 0).mp hz).2.2
  · intro z hz
    refine (hem _).mpr ⟨fun he => hc ?_,fun he => hc (he ▸ hz),h.sub hz⟩
    rw [he] at hz
    simpa using h.core _ hz
  · have hu : Q.card+1 = (P.erase x).card := card_erase_add_one hn
    have := card_erase_add_one hx
    have := h.card
    omega
  rw [insert_comm,show Q = (P.erase x).erase (-x) from rfl,insert_erase hn,insert_erase hx]

end Directions.BandGap.Lift.CapSharp
