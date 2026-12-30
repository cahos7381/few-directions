/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpFamilies

/-!
# Restricting the polygon while retaining all exceptional pairs
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {h k d B n a m : ℕ} {p : ℂ} {P Q A Y : Finset ℂ}

structure Reduced (Q A : Finset ℂ) (a h k B d : ℕ) : Prop where
  size : Q.card = a+2*k
  polygon : A.card = a
  cap : LineBound Q B
  zero : 0 ∉ Q
  centered : LineBound (insert 0 Q) 3
  sub : A ⊆ Q
  onCircle : OnConic A
  unique : ∀ Y ⊆ insert 0 Q, A.card ≤ Y.card → OnConic Y → Y = A
  count : (lines (insert 0 Q)).card + d*k ≤ (k+1)*h

theorem Packed.reduce (g : Packed P h k B d) (ha : 2*k+6 ≤ a) (hh : a ≤ h) :
    ∃ Q A, Reduced Q A a h k B d := by
  have hp : 0 < h := by omega
  have hn := card_roots hp
  have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit hp hx
  obtain ⟨A,hr,hc⟩ := exists_subset_card_eq (show a ≤ (roots h).card by omega)
  let Q := A ∪ (P \ roots h)
  have hq : Q ⊆ P := union_subset (hr.trans g.sub) sdiff_subset
  have hs := insert_subset_insert 0 hq
  have hj : Disjoint A (P \ roots h) :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 (hr hx))
  have hk : (P \ roots h).card = 2*k := by
    rw [card_sdiff_of_subset g.sub,hn,g.size]
    omega
  have ha' : Phase.UnitSet A := fun _ hx => hu _ (hr hx)
  refine ⟨Q,A,?_,hc,g.cap.mono hq,fun he => g.zero (hq he),g.centered.mono hs,
    subset_union_left,circle ha',?_,?_⟩
  · unfold Q;rw [card_union_of_disjoint hj,hk,hc]
  · intro Y hy hyc hcy
    have he : Y \ A ⊆ insert 0 (P \ roots h) := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      exact mem_insert.mpr ((mem_insert.mp (hy hx)).imp_right
        (fun h => (mem_union.mp h).resolve_left hx'))
    have hb := (card_le_card he).trans (card_insert_le ..)
    have ht := card_sdiff_add_card_inter Y A
    have hyu := circle_determines (by omega : 5 ≤ (Y ∩ A).card) ha' hcy
    have hv : Y ∪ roots h ⊆ insert 0 P :=
      union_subset (hy.trans hs) (g.sub.trans (subset_insert ..))
    have hw := g.unique _ hv (hn.ge.trans (card_le_card subset_union_right))
      (circle (fun _ hx => (mem_union.mp hx).elim (hyu _) (hu _)))
    have hr' : Y ⊆ roots h := subset_union_left.trans hw.le
    apply eq_of_subset_of_card_le _ hyc
    intro x hx
    have hx' := (mem_insert.mp (hy hx)).resolve_left (unit_ne (hyu _ hx))
    exact (mem_union.mp hx').resolve_right (fun h => (mem_sdiff.mp h).2 (hr' hx))
  · have hm := card_le_card (codes_mono hs)
    rw [g.same,←card_lines,←card_lines] at hm
    exact (Nat.add_le_add_right hm _).trans g.count

theorem Reduced.gp (g : Reduced Q A a h k 2 d) :
    General Q ∧ (lines Q).card+d*k ≤ (k+1)*h ∧
      ∀ Y ⊆ Q, A.card ≤ Y.card → OnConic Y → Y=A := by
  have hm := card_le_card (codes_mono (subset_insert 0 Q))
  rw [←card_lines,←card_lines] at hm
  exact ⟨g.cap.general,(Nat.add_le_add_right hm _).trans g.count,
    fun Y hy => g.unique Y (hy.trans (subset_insert ..))⟩

end Directions.BandGap.Lift.CapSharp
