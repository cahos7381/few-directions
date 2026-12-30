module

public import Addenda.Counting.Corona28RunnerShells
public import Addenda.Counting.Critical28Assembly

/-!
# An exact multiplication law for critical square roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


namespace Factor

theorem core_sum (s : Split A T h b) (f : Solution A T) :
    (catalogue (slice h T (b*b))).card=(cores T h b b).card+(cores T h b (-b)).card := by
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  rw [←card_union_of_disjoint (cores_disjoint s f)]
  congr 1
  ext X
  rw [mem_union,in_cores ht s.inner.odd,in_cores ht s.inner.odd,
    in_catalogue (slice_unit ht _ _) s.inner.odd]
  constructor
  · intro g
    obtain ⟨c,hc,hg⟩ := Critical.anchor g
    rcases hc with rfl|rfl
    · exact .inl ⟨g,hg⟩
    exact .inr ⟨g,hg⟩
  exact fun h => h.elim And.left And.left

theorem shell_count (s : Split A T h b) (f : Solution A T) (hc : c*c=b*b) :
    (shells T h c).card=(cores T h b c).card*(pinned (proj h T) c).card := by
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  have he {X Y : Finset ℂ} (hp : (X,Y)∈(cores T h b c) ×ˢ (pinned (proj h T) c)) :
      Solution (Critical.assemble h Y c X) T ∧ Split (Critical.assemble h Y c X) T h c ∧
      proj h (Critical.assemble h Y c X)=Y ∧ slice h (Critical.assemble h Y c X) c=X := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨g,hg⟩ := (in_cores ht s.inner.odd).mp hx
    obtain ⟨l,hl⟩ := (in_pinned (power_unit ht h) s.outer.odd).mp hy
    exact s.assemble f l hl hc g hg
  rw [←card_product]
  apply card_bij' (fun B _ => (slice h B c,proj h B))
    (fun p _ => Critical.assemble h p.2 c p.1)
  · intro B hB
    obtain ⟨-,t⟩ := (in_shells ht f.odd).mp hB
    have hi := t.inner
    rw [hc] at hi
    exact mem_product.mpr ⟨(in_cores ht s.inner.odd).mpr ⟨hi,fun _ hx => (in_slice.mp hx).2⟩,
      (in_pinned (power_unit ht h) s.outer.odd).mpr ⟨t.outer,t.alone⟩⟩
  · rintro ⟨X,Y⟩ hp
    exact (in_shells ht f.odd).mpr ⟨(he hp).1,(he hp).2.1⟩
  · intro B hB
    exact ((in_shells ht f.odd).mp hB).2.recover.symm
  rintro ⟨X,Y⟩ hp
  exact Prod.ext (he hp).2.2.2 (he hp).2.2.1

end Factor

/-- Both possible signs of the exceptional anchor are accounted for
exactly once by the critical roots of the inner support. -/
theorem catalogue_recursion (s : Split A T h b) (f : Solution A T) (hr : RigidChoice T)
    (hh : 2≤h) (hl : ∀ B, Solution B T → Low B h) :
    (catalogue T).card=(catalogue (slice h T (b*b))).card*(pinned (proj h T) b).card := by
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  rw [Factor.shell_sum s f hr hh hl,Factor.shell_count s f (c:=b) rfl,
    Factor.shell_count s f (neg_mul_neg b b),pinned_neg (T:=proj h T) (power_unit ht h) s.outer.odd,
    ←add_mul,←Factor.core_sum s f]

theorem catalogue_nonfull (s : Split A T h b) (f : Solution A T) (hr : RigidChoice T)
    (hh : 2≤h) (hl : ∀ B, Solution B T → Low B h) (hd : Reduced (proj h A))
    (hn : proj h T≠layer (proj h T).card (b^2)) :
    (catalogue T).card=(catalogue (slice h T (b*b))).card := by
  rw [catalogue_recursion s f hr hh hl,pinned_single s.outer s.alone hd hn,mul_one]

theorem catalogue_full (s : Split A T h b) (f : Solution A T) (hr : RigidChoice T)
    (hh : 2≤h) (hl : ∀ B, Solution B T → Low B h)
    (he : proj h T=layer (proj h T).card (b^2)) :
    (catalogue T).card=(catalogue (slice h T (b*b))).card*2^((proj h A).card-1) := by
  have hp := s.low.many
  have hw := s.outer.width
  have hq : proj h T=layer (2*(proj h A).card-1) (b^2) := by rw [hw, Nat.add_sub_cancel];exact he
  rw [catalogue_recursion s f hr hh hl,pinned_odd_full (s.label f.unit) (by omega) hq]

end Directions.Corona
