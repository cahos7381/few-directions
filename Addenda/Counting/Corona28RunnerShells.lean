module

public import Addenda.Counting.Corona28RunnerPinned
public import Addenda.Counting.Critical28Packets

/-!
# Separate the two signs without double-counting the local roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


theorem pinned_neg (ht : UnitSet T) (ho : Odd T.card) (b : ℂ) :
    (pinned T (-b)).card=(pinned T b).card := by
  have he := pinned_scale ht ho (by simp : ‖(-1:ℂ)‖=1) b
  simpa [shift_one] using he

namespace Factor

def shells (T : Finset ℂ) (h : ℕ) (c : ℂ) := (catalogue T).filter (fun X => Split X T h c)

def cores (T : Finset ℂ) (h : ℕ) (b c : ℂ) :=
  (catalogue (slice h T (b*b))).filter (fun X => ∀ x∈X, x^h=c)

theorem in_shells (ht : UnitSet T) (ho : Odd T.card) :
    X∈shells T h c ↔ Solution X T ∧ Split X T h c := by
  rw [shells,mem_filter,in_catalogue ht ho]

theorem in_cores (ht : UnitSet T) (ho : Odd (slice h T (b*b)).card) :
    X∈cores T h b c ↔ Solution X (slice h T (b*b)) ∧ ∀ x∈X,x^h=c := by
  rw [cores,mem_filter,in_catalogue (slice_unit ht _ _) ho]

theorem shell_sum (s : Split A T h b) (f : Solution A T) (hr : RigidChoice T)
    (hh : 2≤h) (hl : ∀ B, Solution B T → Low B h) :
    (catalogue T).card=(shells T h b).card+(shells T h (-b)).card := by
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  have hn := unit_ne (s.label f.unit)
  have hd : Disjoint (shells T h b) (shells T h (-b)) := by
    rw [disjoint_left]
    intro B hb hb'
    have t := ((in_shells ht f.odd).mp hb).2
    have t' := ((in_shells ht f.odd).mp hb').2
    exact t.alone.neg_out hn t'.alone.1
  rw [←card_union_of_disjoint hd]
  congr 1
  ext B
  rw [mem_union,in_shells ht f.odd,in_shells ht f.odd,in_catalogue ht f.odd]
  constructor
  · intro g
    obtain ⟨c,hc⟩ := (hl B g).sparse g.unit (by rwa [g.labels]) hh
    have t := hc.split g hr
    rcases s.location f t g hr hh with rfl|rfl
    · exact .inl ⟨g,t⟩
    exact .inr ⟨g,t⟩
  exact fun h => h.elim And.left And.left

theorem cores_disjoint (s : Split A T h b) (f : Solution A T) :
    Disjoint (cores T h b b) (cores T h b (-b)) := by
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  rw [disjoint_left]
  intro X hx hx'
  obtain ⟨g,hg⟩ := (in_cores ht s.inner.odd).mp hx
  obtain ⟨-,hg'⟩ := (in_cores ht s.inner.odd).mp hx'
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<X.card by have := g.width;omega)
  have he := (hg _ hx).symm.trans (hg' _ hx)
  exact unit_ne (s.label f.unit) (by linear_combination he/2)

end Factor

end Directions.Corona
