/-
Derived from wispiANt/lean-proofs, cyclic-restricted-doubling/Bajnok/Lifts.lean
Commit aa5d9c9edc738d66d935960a5584619fcf32fb82. Apache-2.0, see LICENSE.
Modified 2026-12-23 for this project. Imports relocated, audit output removed.
Kept the definitions, two-root lemma and ordinary diagonal bound used here.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

open Finset
open scoped Pointwise
namespace Bajnok
variable {n : ℕ} [NeZero n]
local notation "G" => ZMod n

def wedge (X Y : Finset G) : Finset G :=
  ((X ×ˢ Y).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2

omit [NeZero n] in
lemma mem_wedge {X Y : Finset G} {z : G} :
    z ∈ wedge X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ x + y = z := by
  simp [wedge, and_assoc, exists_and_left]

def dbl (x : G) := x + x

omit [NeZero n] in
lemma dbl_add (x y : G) : dbl (x+y) = dbl x + dbl y := by unfold dbl; abel

lemma two_roots {x y z : G} (h : dbl x = dbl y) (k : dbl x = dbl z)
    (ne : x ≠ y) : z = x ∨ z = y := by
  have aux (a : G) : a.val + a.val = (dbl a).val ∨ a.val + a.val = (dbl a).val + n := by
    rcases lt_or_ge (a.val + a.val) n with l | l
    · exact Or.inl (ZMod.val_add_of_lt l).symm
    · exact Or.inr (ZMod.val_add_val_of_le l)
  have X := aux x
  have Y := aux y
  have Z := aux z
  rw [← h] at Y
  rw [← k] at Z
  have inj := ZMod.val_injective n
  have := mt (@inj x y) ne
  exact (show z.val = x.val ∨ z.val = y.val by omega).imp (@inj z x) (@inj z y)

def UniqueAt (X Y : Finset G) (a : G) : Prop :=
  a ∈ X ∧ a ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, x + y = dbl a → x = a ∧ y = a

/- Scherk–Kemperman in the diagonal case, by transferring points from Y to X. -/
omit [NeZero n] in
theorem ordinary (X Y : Finset G) (a : G) (h : UniqueAt X Y a) :
    X.card + Y.card ≤ (X+Y).card + 1 := by
  induction Y using Finset.strongInductionOn generalizing X with
  | _ Y ih =>
    obtain ⟨ha,hb,uniq⟩ := h
    by_cases small : Y.card ≤ 1
    · have le : X.card ≤ (X+Y).card := by
        apply card_le_card_of_injOn (fun x => x+a)
        · exact fun x hx => mem_add.mpr ⟨_,hx,_,hb,rfl⟩
        · exact fun _ _ _ _ e => add_right_cancel e
      omega
    obtain ⟨y,hy,ne⟩ : ∃ y ∈ Y, y ≠ a := by
      by_contra! hn
      exact small (le_trans (card_le_card (show Y ⊆ {a} from
        fun z hz => mem_singleton.mpr (hn z hz))) (by simp))
    obtain ⟨x,hx,out⟩ : ∃ x ∈ X, x + y - a ∉ X := by
      by_contra! hn
      let f := fun x : G => x + y - a
      have eq : X.image f = X := by
        apply eq_of_subset_of_card_le (image_subset_iff.mpr hn)
        rw [card_image_of_injective _ (show Function.Injective f from
          fun _ _ e => add_right_cancel (sub_left_inj.mp e))]
      obtain ⟨z,hz,e⟩ := mem_image.mp (eq.symm ▸ ha : a ∈ X.image f)
      exact ne (uniq z hz y hy (sub_eq_iff_eq_add.mp e)).2
    let f := fun t : G => x + t - a
    let T := Y.filter fun t => f t ∈ X
    let E := Y.filter fun t => f t ∉ X
    let U := X ∪ E.image f
    have haT : a ∈ T := mem_filter.mpr ⟨hb,by simpa [f] using hx⟩
    have ss : T ⊂ Y := ⟨filter_subset _ _,fun sub => out (mem_filter.mp (sub hy)).2⟩
    have swap (t u : G) : f t + u = f u + t := by unfold f; abel
    have hu : UniqueAt U T a := by
      refine ⟨mem_union_left _ ha,haT,?_⟩
      intro z hz u htu e
      obtain ⟨hu,hfu⟩ := mem_filter.mp htu
      rcases mem_union.mp hz with hz | hz
      · exact uniq _ hz _ hu e
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨ht,hn⟩ := mem_filter.mp ht
      have et := (uniq _ hfu _ ht ((swap u t).trans e)).2
      subst t
      exact (hn (mem_filter.mp haT).2).elim
    have sub : U+T ⊆ X+Y := by
      intro w hw
      obtain ⟨z,hz,u,htu,rfl⟩ := mem_add.mp hw
      obtain ⟨hu,hfu⟩ := mem_filter.mp htu
      rcases mem_union.mp hz with hz | hz
      · exact mem_add.mpr ⟨_,hz,_,hu,rfl⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact mem_add.mpr ⟨_,hfu,_,(mem_filter.mp ht).1,swap u t⟩
    have dis : Disjoint X (E.image f) := by
      apply disjoint_left.mpr
      intro z hz he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ht).2 hz
    have count : U.card = X.card + E.card := by
      unfold U
      rw [card_union_of_disjoint dis,
        card_image_of_injective _ (show Function.Injective f from
          fun _ _ e => add_left_cancel (sub_left_inj.mp e))]
    have part : T.card + E.card = Y.card := card_filter_add_card_filter_not _
    have := ih T ss U hu
    have := card_le_card sub
    omega

end Bajnok
