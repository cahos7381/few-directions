/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpPolygon

/-!
# The upper count and its equality case on a fixed polygonal trace
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim
variable {P Q A C : Finset ℂ} {x y : ℂ} {D h j k : ℕ}

/-- Having attained the upper count is inherited by any subfamily of pairs. -/
theorem Extended.hereditary (g : Extended C P k) (he : ceiling C k ≤ (lines P).card)
    (u : Extended C Q j) (hs : Q ⊆ P) : (lines Q).card = ceiling C j := by
  induction k generalizing P with
  | zero =>
    have hm := card_le_card hs
    rw [g.card,u.card] at hm
    have hj : j=0 := by omega
    have hq : Q=P := eq_of_subset_of_card_le hs (by rw [g.card,u.card,hj])
    rw [hj,hq]
    exact le_antisymm g.upper he
  | succ k ih =>
    by_cases hj : j=k+1
    · have hq : Q=P := eq_of_subset_of_card_le hs (by rw [g.card,u.card,hj])
      rw [hj,hq]
      exact le_antisymm g.upper he
    have hm := card_le_card hs
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show Q.card < P.card by rw [g.card,u.card] at hm ⊢;omega)
    obtain ⟨T,hT,rfl,_,ht⟩ := g.fresh_last he hx (fun hc => hn (u.sub hc))
    apply ih hT ht.ge
    intro z hz
    rcases mem_insert.mp (hs hz) with rfl|h'
    · exact (hn (by simpa using u.symm _ hz)).elim
    exact (mem_insert.mp h').resolve_left (fun e => hn (e ▸ hz))

/-- The maximum is measured relative to the retained circular trace, including
each antipode of a retained point once. -/
def peak (A : Finset ℂ) (D h : ℕ) := h + (D-1)*(both A).card + (D-1)^2

namespace Extreme

theorem peak_eq (g : Extreme P A D h) : peak A D h = ceiling (both A) (D-1) := by
  rw [peak,ceiling,card_lines,g.old,g.layer.card g.pos]

theorem count (g : Extreme P A D h) : (lines P).card = (lines (completed P A)).card := by
  rw [card_lines,card_lines,g.equal_codes]

theorem upper (g : Extreme P A D h) : (lines P).card ≤ peak A D h := by
  rw [g.peak_eq,g.count]
  exact g.extended.upper

/-- If the deficit is at most δ then after deleting at most δ pairs
the reduced configuration attains its own upper count. -/
theorem repair (g : Extreme P A D h) {δ : ℕ} (hd : peak A D h ≤ (lines P).card + δ) :
    ∃ j ≤ D-1, D-1 ≤ j+δ ∧ ∃ T ⊆ completed P A, Extended (both A) T j ∧
      General T ∧ (lines T).card = peak A (j+1) h ∧ LineBound (insert 0 T) 3 := by
  obtain ⟨j,hj,T,ht,hu,hg,hf,hm⟩ := g.extended.thin
  rw [g.peak_eq,g.count] at hd
  refine ⟨j,hj,by omega,T,ht,hu,hg,?_,(LineBound.of_general hg).insert_point 0⟩
  rw [hf,ceiling,card_lines,g.old,g.layer.card g.pos,peak,Nat.add_sub_cancel]

theorem rigid (g : Extreme P A D h) (he : peak A D h ≤ (lines P).card) :
    General (completed P A) ∧ General (P.erase 0) ∧ LineBound (insert 0 P) 3 ∧
      (∀ j T, Extended (both A) T j → T ⊆ completed P A → (lines T).card = peak A (j+1) h) := by
  rw [g.peak_eq,g.count] at he
  have hg := g.extended.rigid he
  refine ⟨hg,hg.mono g.sub_completed,((LineBound.of_general hg).insert_point 0).mono
    (insert_subset (mem_insert_self ..) g.with_center),?_⟩
  intro j T ht hs
  rw [g.extended.hereditary he ht hs,ceiling,card_lines,g.old,g.layer.card g.pos,
    peak,Nat.add_sub_cancel]

/-- In the three-point line setting, the diameter of any exceptional pair
is disjoint from every other nonzero point. -/
theorem radial (g : Extreme P A D h) (hb : LineBound P 3) (hz : 0 ∈ P)
    (hx : x ∈ (P \ A).erase 0) (hy : y ∈ P.erase 0) (hc : code y = code x) :
    y = x ∨ y = -x := by
  by_contra! hn
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  have hx' := (mem_erase.mp hx).1
  have hs : ({y,-x,x,0} : Finset ℂ) ⊆ P := insert_subset hy (insert_subset
    (mem_sdiff.mp (mem_erase.mp (g.pair x hx)).2).1 (insert_subset
      (mem_sdiff.mp (mem_erase.mp hx).2).1 (singleton_subset_iff.mpr hz)))
  have hh := hb.by_code (p := 0) (d := code x) hs (by
    intro z hz' he
    simp only [mem_insert,mem_singleton] at hz'
    rcases hz' with rfl|rfl|rfl|rfl <;> simp_all only [sub_zero,code_neg,ne_eq,not_true_eq_false])
  have hne : -x ≠ x := fun he => hx' (neg_eq_self.mp he)
  simp [hn.1,hn.2,hy',hne,hx'] at hh

theorem radial_free (g : Extreme P A D h) (hb : LineBound P 3) (hz : 0 ∈ P)
    (hx : x ∈ (P \ A).erase 0) (hy : y ∈ A) : code y ≠ code x := by
  intro hc
  rcases g.radial hb hz hx (g.sub_trim hy) hc with he|he
  · exact (mem_sdiff.mp (mem_erase.mp hx).2).2 (he ▸ hy)
  exact (mem_sdiff.mp (mem_erase.mp (g.pair x hx)).2).2 (he ▸ hy)

end Extreme
end Directions.BandGap.Lift.CapSharp
