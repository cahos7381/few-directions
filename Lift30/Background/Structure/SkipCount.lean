module

public import Lift30.Background.Structure.PairedExact

/-!
# The odd interior counts just below twice the number of points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Skip

open Chord

variable {n j : ℕ} {q z w : ℂ} {D : Finset ℂ}

structure OneSecant (n j : ℕ) (q : ℂ) : Prop extends Position n j q where
  through : Through q (left n j) (right n j)
  only : ∀ z ∈ roots n, ∀ w ∈ roots n, Through q z w → z ≠ w →
    (z = left n j ∧ w = right n j) ∨ (z = right n j ∧ w = left n j)

namespace OneSecant

theorem general (b : OneSecant n j q) (a : Window n j) : General (figure n j q) := by
  apply Trim.general (a.retained.unit a.pos) b.nz b.outside.ne'
  · intro x hx y hy hn h
    rcases b.only _ (a.layer.sub hx) _ (a.layer.sub hy) h hn with h|h
    · exact (mem_polygon.mp hx).2.1 h.1
    exact (mem_polygon.mp hy).2.1 h.2
  · intro x hx y hy hn h
    rcases b.only _ (Moving.neg_root a.pos a.even (a.layer.sub hx)) _
      (Moving.neg_root a.pos a.even (a.layer.sub hy)) h (neg_inj.not.mpr hn) with h|h
    · exact (mem_polygon.mp hy).2.2 (neg_eq_iff_eq_neg.mp h.2)
    exact (mem_polygon.mp hx).2.2 (neg_eq_iff_eq_neg.mp h.1)
  intro x hx h
  have hxr := a.layer.sub hx
  have hn : -x ≠ x := fun e => unit_ne (roots_unit a.pos hxr) (neg_eq_self.mp e)
  rcases b.only _ (Moving.neg_root a.pos a.even hxr) _ hxr h hn with h|h
  · exact a.separate (by rw [←h.1,←h.2])
  exact a.separate (by rw [←h.1,←h.2,neg_neg])

theorem count_old (b : OneSecant n j q) (a : Window n j) (ha : code q ∉ roots n)
    (hd : D ⊆ roots n) (hf : ∀ x ∈ roots n, fan q x ∈ roots n ↔ x ∈ D) :
    (lines (figure n j q)).card + D.card = 2*n+1 := by
  have h := Trim.exact_count a.pos a.even a.layer b.nz b.outside.ne' (b.general a)
    (by rwa [a.full] : D ⊆ Trim.both (polygon n j)) (by rwa [a.full])
  rwa [a.full,card_roots a.pos,ite_eq_right ha,←two_mul] at h

theorem no_contact (b : OneSecant n j q) (a : Window n j) (ha : code q ∉ roots n)
    (hf : ∀ x ∈ roots n, x ≠ left n j → x ≠ right n j → fan q x ∉ roots n) :
    (lines (figure n j q)).card = 2*n-1 := by
  have hd : ({left n j,right n j} : Finset ℂ) ⊆ roots n :=
    insert_subset a.hL (singleton_subset_iff.mpr a.hR)
  have h := b.count_old a ha hd (by
    intro x hx
    rw [mem_insert,mem_singleton]
    constructor
    · intro h
      by_contra! e
      exact hf _ hx e.1 e.2 h
    rw [Trim.root_fan a.pos a.even b.outside.ne' hx]
    rintro (rfl|rfl)
    · exact ⟨_,a.hR,b.through⟩
    exact ⟨_,a.hL,b.through.swap⟩)
  rw [card_pair a.distinct] at h
  omega

end OneSecant

namespace Window

theorem unique (a : Window n j) (hn : 107520 < n) (hj : Odd j)
    (hz : z ∈ roots n) (hw : w ∈ roots n) (hc : Through (pole n j) z w) :
    (z = 1 ∧ w = 1) ∨ (z = left n j ∧ w = right n j) ∨
      (z = right n j ∧ w = left n j) := by
  have h := Cot.skip_one hn a.even hj a.outside.ne' a.touch a.through hz hw hc
  change z = 1 ∨ z = left n j ∨ z = right n j at h
  rcases h with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,through_unique a.outside.ne' norm_one hc a.touch⟩
  · exact Or.inr (Or.inl ⟨rfl,through_unique a.outside.ne' (roots_unit a.pos a.hL) hc a.through⟩)
  exact Or.inr (Or.inr ⟨rfl,through_unique a.outside.ne' (roots_unit a.pos a.hR) hc a.through.swap⟩)

theorem axis (a : Window n j) (hn : 107520 < n) (hj : Odd j) :
    code (pole n j) ∉ roots n := by
  intro hx
  obtain ⟨ht,he⟩ := second_contact a.here.nz a.outside.ne' a.touch norm_one
  rw [div_one] at ht he
  rcases a.unique hn hj hx hx ht with h|h|h
  · exact he h.1.symm
  · exact a.distinct (h.1.symm.trans h.2)
  exact a.distinct (h.2.symm.trans h.1)

theorem secant (a : Window n j) (hn : 107520 < n) (hj : Odd j) :
    OneSecant n j (pole n j) :=
  ⟨a.here,a.through,fun _ hz _ hw hc he =>
    (a.unique hn hj hz hw hc).resolve_left (fun h => he (h.1.trans h.2.symm))⟩

theorem directions (a : Window n j) (hn : 107520 < n) (hj : Odd j) :
    (lines (figure n j (pole n j))).card = 2*n-2 := by
  have hd : ({1,left n j,right n j} : Finset ℂ) ⊆ roots n :=
    insert_subset (one_mem_roots a.pos) (insert_subset a.hL (singleton_subset_iff.mpr a.hR))
  have h := (a.secant hn hj).count_old a (a.axis hn hj) hd (by
    intro x hx
    rw [mem_insert,mem_insert,mem_singleton,Trim.root_fan a.pos a.even a.outside.ne' hx]
    constructor
    · rintro ⟨y,hy,he⟩
      have := a.unique hn hj hx hy he
      tauto
    rintro (rfl|rfl|rfl)
    · exact ⟨_,one_mem_roots a.pos,a.touch⟩
    · exact ⟨_,a.hR,a.through⟩
    exact ⟨_,a.hL,a.through.swap⟩)
  have hne : (1 : ℂ) ∉ ({left n j,right n j} : Finset ℂ) := by
    rw [mem_insert,mem_singleton]
    have hs := a.stop
    exact not_or.mpr ⟨((Apex.edge_root a.pos).pow_ne_one_of_pos_of_lt a.start.ne'
      (by omega)).symm,((Apex.edge_root a.pos).pow_ne_one_of_pos_of_lt
        (by omega : j+2 ≠ 0) (by omega)).symm⟩
  rw [card_insert_of_notMem hne,card_pair a.distinct] at h
  omega

theorem attains (a : Window n j) (hn : 107520 < n) (hj : Odd j) :
    Attains n (2*j-1) (2*n-2) :=
  let hg := (a.secant hn hj).general a
  ⟨_,a.here.size a,hg,a.here.count a hg,a.directions hn hj⟩

end Window

end Skip

end Directions
