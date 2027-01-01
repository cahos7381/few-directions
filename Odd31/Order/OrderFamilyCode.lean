/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderRows
public import Odd31.Order.OrderSeparation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Codes for the four infinite families after the small affine
identifications have been made. -/

namespace OrderTypes

inductive FamilyCode where
  | polygon (s : ℕ)
  | axes (m n : ℕ)
  | rows (r k a b : ℕ)
  deriving DecidableEq, Repr

def rowCode (full : Bool) (r m n : ℕ) : FamilyCode :=
  .rows r (m+n) (if full then m else min m ((r-1)/2)) (if full then n else min n (r/2))

def FamilyCode.size : FamilyCode → ℕ
  | .polygon s => 2*s+1
  | .axes m n => 2*(m+n)+1
  | .rows r k _ _ => 2*(k+r)+1

theorem rowCode_size (full : Bool) (r m n : ℕ) :
    (rowCode full r m n).size = 2*(m+n+r)+1 := by cases full <;> rfl

end OrderTypes

open OrderTypes

namespace FamilyKey

variable {P Q : Finset ℂ} {f : ℂ → ℂ} {A : Finset ℝ} {q : ℝ} {m n s : ℕ}

/-- The two conventions coincide on axes and polygons. In the three-row
case the ordinary code only records each radius chain up to its visible end. -/
def signature (full : Bool) : FamilyKey → FamilyCode
  | pencil A _ _ _ => .axes 1 A.card
  | cross _ m n _ _ _ => .axes m n
  | rows r m n _ _ => rowCode full r m n
  | polygon s _ => .polygon s

theorem signature_size (full : Bool) (k : FamilyKey) :
    (k.signature full).size = k.model.card := by
  cases k with
  | pencil A ha hmin _ =>
    have hA : Based A := ⟨ha,hmin⟩
    rw [signature,FamilyCode.size,model,axes_card hA.pos based_unit.pos,card_singleton,add_comm 1]
  | cross q m n hq _ _ =>
    rw [signature,FamilyCode.size,model,axes_card (Pos.powers hq _) (Pos.powers hq _),
      powers_card hq,powers_card hq]
  | rows r m n _ _ => rw [signature,rowCode_size,model,rows_card]
  | polygon s hs => rw [signature,FamilyCode.size,model,polygon_card hs]

private theorem no_poly (h : Centered P (insert 0 (roots (2*s))) f) (hs : 2≤s)
    (hg : ¬General (P.erase 0)) : False := by
  have hh := polygon_model hs
  exact hg (h.general ((polygon_iff_erase hh.critical (polygon s hs).balanced).mp hh))

private theorem pencil_cross (h : Centered (axesModel A {1})
    (axesModel (powers q m) (powers q n)) f) (ha : Based A) (hq : 1<q)
    (hm : 2≤m) (hn : m≤n) : False := by
  have he := axes_sizes h ha based_unit.pos (Pos.powers hq _) (Pos.powers hq _)
  rw [card_singleton,powers_card hq,powers_card hq] at he
  omega

theorem signature_eq_of_order {k l : FamilyKey} (full : Bool)
    (h : SameOrder k.model l.model) (hp : full=true → ParallelOrder k.model l.model) :
    k.signature full = l.signature full := by
  obtain ⟨f,hf⟩ := centered k.model_critical k.balanced l.balanced h
  obtain ⟨g,hg⟩ := centered l.model_critical l.balanced k.balanced h.symm
  cases k with
  | pencil A ha hmin hm =>
    have hA : Based A := ⟨ha,hmin⟩
    cases l with
    | pencil B hb hmin' hm' =>
      have hB : Based B := ⟨hb,hmin'⟩
      have hc := axes_sizes hf hA based_unit.pos hB.pos based_unit.pos
      simp only [card_singleton] at hc
      rw [signature,signature,show A.card=B.card by omega]
    | cross q m n hq hi hj => exact (pencil_cross hf hA hq hi hj).elim
    | rows r m n hr hb => exact (OrderTypes.rows_no_axes hg hr hb).elim
    | polygon s hs => exact (no_poly hf hs (pencil_nongeneral hA hm)).elim
  | cross q m n hq hm hn =>
    cases l with
    | pencil B hb hmin' hm' => exact (pencil_cross hg ⟨hb,hmin'⟩ hq hm hn).elim
    | cross t i j ht hi hj =>
      have hc := axes_sizes hf (based_powers hq (show 0<m by omega)) (Pos.powers hq _)
        (Pos.powers ht _) (Pos.powers ht _)
      simp only [powers_card hq,powers_card ht] at hc
      rw [signature,signature,show m=i by omega,show n=j by omega]
    | rows r i j hr hb => exact (OrderTypes.rows_no_axes hg hr hb).elim
    | polygon s hs => exact (no_poly hf hs (cross_nongeneral hq hm n)).elim
  | rows r m n hr hb =>
    cases l with
    | pencil => exact (OrderTypes.rows_no_axes hf hr hb).elim
    | cross => exact (OrderTypes.rows_no_axes hf hr hb).elim
    | rows s i j hs hc =>
      cases full with
      | false =>
        exact FamilyCode.rows.injEq .. |>.mpr ((Rows.order_iff hr hb hs hc).mp h)
      | true =>
        obtain ⟨rfl,rfl,rfl⟩ := (Rows.parallel_iff hr hb hs hc).mp (hp rfl)
        rfl
    | polygon s hs => exact (no_poly hf hs (rows_nongeneral hb)).elim
  | polygon s hs =>
    cases l with
    | pencil A ha hmin hm => exact (no_poly hg hs (pencil_nongeneral ⟨ha,hmin⟩ hm)).elim
    | cross q m n hq hm hn => exact (no_poly hg hs (cross_nongeneral hq hm n)).elim
    | rows r m n hr hb => exact (no_poly hg hs (rows_nongeneral hb)).elim
    | polygon t ht =>
      have he := hf.orient.card
      rw [model,model,polygon_card hs,polygon_card ht] at he
      rw [signature,signature,show s=t by omega]

theorem equivalent_of_signature {k l : FamilyKey} {full : Bool}
    (he : k.signature full = l.signature full) :
    SameOrder k.model l.model ∧ (full=true → ChordOrder k.model l.model) := by
  have lift {X Y : Finset ℂ} (h : ChordOrder X Y) :
      SameOrder X Y ∧ (full=true → ChordOrder X Y) := ⟨h.parallel.order,fun _ => h⟩
  cases k with
  | pencil A ha hmin hm =>
    have hA : Based A := ⟨ha,hmin⟩
    cases l with
    | pencil B hb hmin' hm' =>
      have hB : Based B := ⟨hb,hmin'⟩
      simp only [signature,FamilyCode.axes.injEq] at he
      exact lift (TwoAxes.pencil hA.pos hB.pos he.2)
    | cross q m n hq hi hj =>
      simp only [signature,FamilyCode.axes.injEq] at he
      omega
    | rows => simp [signature,rowCode] at he
    | polygon => simp [signature] at he
  | cross q m n hq hm hn =>
    cases l with
    | pencil =>
      simp only [signature,FamilyCode.axes.injEq] at he
      omega
    | cross t i j ht hi hj =>
      simp only [signature,FamilyCode.axes.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact lift (TwoAxes.cross hq ht m n)
    | rows => simp [signature,rowCode] at he
    | polygon => simp [signature] at he
  | rows r m n hr hb =>
    cases l with
    | pencil => simp [signature,rowCode] at he
    | cross => simp [signature,rowCode] at he
    | rows s i j hs hc =>
      cases full with
      | false =>
        exact ⟨(Rows.order_iff hr hb hs hc).mpr ((FamilyCode.rows.injEq ..).mp he),
          fun h => by contradiction⟩
      | true =>
        simp only [signature,rowCode,ite_true,FamilyCode.rows.injEq] at he
        obtain ⟨rfl,_,rfl,rfl⟩ := he
        exact lift (ChordOrder.refl _)
    | polygon => simp [signature,rowCode] at he
  | polygon s hs =>
    cases l with
    | pencil => simp [signature] at he
    | cross => simp [signature] at he
    | rows => simp [signature,rowCode] at he
    | polygon t ht =>
      simp only [signature,FamilyCode.polygon.injEq] at he
      subst t
      exact lift (ChordOrder.refl _)

variable {k l : FamilyKey}

theorem Realizes.order_iff (hp : k.Realizes P) (hq : l.Realizes Q) :
    SameOrder P Q ↔ k.signature false = l.signature false := by
  constructor
  · intro h
    exact signature_eq_of_order false (hp.chord.parallel.order.symm.trans
      (h.trans hq.chord.parallel.order)) (fun e => by contradiction)
  intro he
  exact hp.chord.parallel.order.trans ((equivalent_of_signature he).1.trans
    hq.chord.parallel.order.symm)

theorem Realizes.signature_of_parallel (hp : k.Realizes P) (hq : l.Realizes Q)
    (h : ParallelOrder P Q) : k.signature true = l.signature true := by
  have ht := hp.chord.parallel.symm.trans (h.trans hq.chord.parallel)
  exact signature_eq_of_order true ht.order (fun _ => ht)

theorem Realizes.chord_of_signature (hp : k.Realizes P) (hq : l.Realizes Q)
    (he : k.signature true = l.signature true) : ChordOrder P Q :=
  hp.chord.trans (((equivalent_of_signature he).2 rfl).trans hq.chord.symm)

theorem Realizes.parallel_iff (hp : k.Realizes P) (hq : l.Realizes Q) :
    ParallelOrder P Q ↔ k.signature true = l.signature true :=
  ⟨hp.signature_of_parallel hq,fun he => (hp.chord_of_signature hq he).parallel⟩

theorem Realizes.chord_iff (hp : k.Realizes P) (hq : l.Realizes Q) :
    ChordOrder P Q ↔ k.signature true = l.signature true :=
  ⟨fun h => hp.signature_of_parallel hq h.parallel,hp.chord_of_signature hq⟩

end FamilyKey

end Directions.Critical
