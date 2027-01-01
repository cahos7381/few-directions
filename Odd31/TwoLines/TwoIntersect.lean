/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoCenter
public import Odd31.TwoLines.TwoParallel

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

theorem layer_insert (hi : a.im=0) :
    axes (insert a.re A) B Z=insert a (axes A B Z) := by
  have he : (⟨a.re,0⟩:ℂ)=a := Complex.ext rfl hi.symm
  rw [axes,layer,image_insert,he,insert_union,insert_union]
  rfl

theorem post_insert (hr : a.re=0) :
    axes A (insert a.im B) Z=insert a (axes A B Z) := by
  have he : (⟨0,a.im⟩:ℂ)=a := Complex.ext hr.symm rfl
  rw [axes,post,image_insert,he,union_insert,insert_union]
  rfl

namespace Proper

theorem paired_of_completion (h : Proper A B) (ha : Completion (axes A B {0}) a) :
    paired A ∨ paired B := by
  have hn : a≠0 := fun he => ha.1 (he.symm ▸ sub_z (mem_singleton_self _))
  rcases h.inserted_axis (Subset.refl _) (mem_singleton_self _) ha with hr | hi
  · have hi : a.im≠0 := fun he => hn (Complex.ext hr he)
    have hu : Proper A (insert a.im B) :=
      ⟨h.nz,mem_insert.not.mpr (not_or.mpr ⟨Ne.symm hi,h.nz'⟩),h.num,
        h.den.trans (card_le_card (subset_insert ..))⟩
    exact Or.inl (hu.full_if_critical (by rw [post_insert hr];exact ha.2)).1
  have hr : a.re≠0 := fun he => hn (Complex.ext he hi)
  have hu : Proper (insert a.re A) B :=
    ⟨mem_insert.not.mpr (not_or.mpr ⟨Ne.symm hr,h.nz⟩),h.nz',
      h.num.trans (card_le_card (subset_insert ..)),h.den⟩
  exact Or.inr (hu.full_if_critical (by rw [layer_insert hi];exact ha.2)).2.1

theorem axes_completion_iff (h : Proper A B) (hz : Z⊆{(0:ℂ)}) (hc : EvenCritical (axes A B Z)) :
    (∃ a, Completion (axes A B Z) a) ↔ paired A ∧ paired B := by
  have hf := ((h.axes_iff hz).mp hc).2
  rcases hf with ⟨hk,ha,hb,_⟩|⟨ha,hb,hg,_⟩
  · have he : Z={(0:ℂ)} := eq_of_subset_of_card_le hz (by rw [hk,card_singleton])
    subst Z
    refine ⟨?_,fun hh => (ha hh.1).elim⟩
    rintro ⟨a,hh⟩
    exact ((h.paired_of_completion hh).elim ha hb).elim
  have hu : gap A+gap B≤1 := hg.le.trans ((card_le_card hz).trans_eq (card_singleton _))
  obtain ⟨a,hh,_⟩ := (near_centre_iff hc).mp (axes_near hz hu)
  exact iff_of_true ⟨a,hh⟩ ⟨ha,hb⟩

theorem axes_impossible_iff (h : Proper A B) (hz : Z⊆{(0:ℂ)}) :
    EvenCritical (axes A B Z) ∧ ¬ (∃ a, Completion (axes A B Z) a) ↔
    Z={(0:ℂ)} ∧ Odd (A.card+B.card) ∧ ¬paired A ∧ ¬paired B ∧
      ∃ q, 1 < |q| ∧ GP A q ∧ GP B q := by
  constructor
  · rintro ⟨hc,hn⟩
    obtain ⟨he,hf⟩ := (h.axes_iff hz).mp hc
    rcases hf with ⟨hk,ha,hb,hh⟩|⟨ha,hb,_⟩
    · have hu : Z={(0:ℂ)} := eq_of_subset_of_card_le hz (by rw [hk,card_singleton])
      obtain ⟨k,hk'⟩ := he
      exact ⟨hu,⟨k-1,by omega⟩,ha,hb,hh⟩
    exact (hn ((h.axes_completion_iff hz hc).mpr ⟨ha,hb⟩)).elim
  rintro ⟨rfl,⟨k,hk⟩,ha,hb,hh⟩
  have hc := (h.axes_iff hz).mpr
    ⟨⟨k+1,by rw [card_singleton];omega⟩,Or.inl ⟨card_singleton _,ha,hb,hh⟩⟩
  exact ⟨hc,fun hn => ha ((h.axes_completion_iff hz hc).mp hn).1⟩

end Proper

end TwoLine


end Directions.Critical
