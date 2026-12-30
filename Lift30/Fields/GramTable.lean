/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramPaired
/-!
# Endpoint table when all admissible orders are at most six
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes


theorem Compatible.orders (o : Compatible K h g) (hb : OrderBound K 6) (hh : 0<h) :
    h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=6 := by
  have ht := o.bound hb
  by_cases hl : 4≤h
  · obtain ⟨u,_,_,_,ho⟩ := o
    have hw := Complex.isPrimitiveRoot_exp h (by omega)
    have ha := adm_of_axes hl hw (ho _ ((mem_roots hh).mpr hw.pow_eq_one))
    have he := (hb.maximal ha (by omega)).even
    rw [Nat.even_iff] at he
    omega
  omega

/-- The arithmetic of the two endpoint profiles. Here n and m denote the
endpoint populations, i and j the restricted product counts, and l the total
number of missing points outside the first polygon. -/
theorem table (ha : Stats h n i) (hb : Stats h m j) (hl : 2*l<n) (hc : h≤m+l)
    (hh : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=6) :
    i+j+2*l+4=2*n+h ↔
      ((h=2 ∨ h=4) ∧ n=h+l) ∨
      (h=6 ∧ n+1=h+l) ∨
      (h=6 ∧ n+2=h+l ∧ ((n=4 ∧ i=4) ∨ (m=4 ∧ j=4))) := by
  obtain ⟨hn,h₁,h₂,h₃,h₄⟩ := ha
  obtain ⟨hm,h₅,h₆,h₇,h₈⟩ := hb
  rcases hh with rfl|rfl|rfl|rfl|rfl <;> omega

def PairEnd (P : Finset ℂ) := P.card=4 ∧ Symmetric P

def Profile (P : Finset ℂ) (a g : ℂ) (h k : ℕ) : Prop :=
  ((h=2 ∨ h=4) ∧ P.card=k*h) ∨
  (h=6 ∧ P.card+1=k*h) ∨
  (h=6 ∧ P.card+2=k*h ∧
    (PairEnd (tip P a h) ∨ PairEnd (flank P a g h k)))

theorem pair_end (hu : UnitSet P) : PairEnd P ↔ P.card=4 ∧ (products P).card=4 :=
  ⟨fun h => ⟨h.1,four_of_symmetric hu h.1 h.2⟩,
    fun h => ⟨h.1,symmetric_of_four hu h.1 h.2.le⟩⟩

theorem cut_table (c : Corona.Cut P a g h k)
    (hh : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=6) :
    (codes P).card+4=2*P.card ↔ Profile P a g h k := by
  have hk := c.frame.width
  have hf : h≤(flank P a g h k).card+Corona.loss P a g h k :=
    c.others (i:=k-1) (by omega) (by omega)
  have hb := c.point_count
  rw [Nat.sub_mul,one_mul] at hb
  have := Nat.le_mul_of_pos_left h (show 0<k by omega)
  rw [ends_iff c,table (first_stats c) (last_stats c) c.tip_large hf hh,
    Profile,pair_end c.tip_unit,pair_end (tips_unit c)]
  omega

theorem Profile.cut (f : Corona.Frame a g h k) (hs : P⊆stack a g h k)
    (o : Profile P a g h k) : Corona.Cut P a g h k := by
  have ht := card_le_card (f.tip_square P)
  rw [card_layer f.pos (unit_ne f.square.anchor)] at ht
  have hh := f.loss_eq hs
  have hk := f.width
  rw [Nat.sub_mul,one_mul] at hh
  have := Nat.le_mul_of_pos_left h (show 0<k by omega)
  refine ⟨f,hs,?_⟩
  unfold Profile at o
  omega

theorem Profile.codes (f : Corona.Frame a g h k) (hs : P⊆stack a g h k)
    (o : Profile P a g h k) : (codes P).card+4=2*P.card :=
  (cut_table (o.cut f hs) (by unfold Profile at o;omega)).mpr o

end Directions.BandGap.Lift.Drop.Gram
