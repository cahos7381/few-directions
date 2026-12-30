/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterRadii
/-!
# A single two-endpoint test for every deficiency at least three
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


theorem class_bound (hu : UnitSet P) (hp : Over K P) (hb : OrderBound K t) :
    P.card ≤ t*Corona.classes P := by
  apply card_le_mul_card_image (f:=φ) P t
  intro x hx
  have hs : cell P x⊆P := filter_subset ..
  change (cell P x).card≤t
  by_cases hn : 5≤(cell P x).card
  · refine pure_small (fun _ hy => hu _ (hs hy)) (hp.mono hs) hn ?_ hb
    apply card_le_one_iff.mpr
    intro y z hy hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact (mem_cell.mp hv).2.trans (mem_cell.mp hw).2.symm
  have := hb.six
  omega

theorem five_phases (hu : UnitSet P) (hp : Over K P) (hb : OrderBound K t)
    (hn : 4*t<P.card) : 5≤Corona.classes P := by
  by_contra! h
  have hi := (class_bound hu hp hb).trans (Nat.mul_le_mul_left t (by omega : Corona.classes P≤4))
  omega

/-- Either the ordinary product is small, or only the two ends may be deficient. -/
def Fringe (P : Finset ℂ) (a g : ℂ) (h k : ℕ) : Prop :=
  Corona.Cut P a g h (k+2) ∨ Border P a g h k

theorem Fringe.frame (r : Fringe P a g h k) : Corona.Frame a g h (k+2) :=
  r.elim (fun c => c.frame) (fun c => c.frame)

theorem Fringe.sub (r : Fringe P a g h k) : P⊆stack a g h (k+2) :=
  r.elim (fun c => c.sub) (fun c => c.sub)

theorem Fringe.unit (r : Fringe P a g h k) : UnitSet P :=
  r.elim (fun c => c.unit) (fun c => c.unit)

theorem Fringe.compatible (r : Fringe P a g h k) (hp : Over K P) (hn : 5≤P.card) :
    Compatible K h g :=
  r.elim (fun c => Gram.compatible c hp hn) (fun c => c.compatible hp hn)

def Test (P : Finset ℂ) (a g : ℂ) (h k s : ℕ) : Prop :=
  (products (tip P a h)).card+(products (tip P (a*g^(k+1)) h)).card+
    2*Corona.loss P a g h (k+2)+s=2*(tip P a h).card+h

theorem Fringe.test (r : Fringe P a g h k) : (codes P).card+s=2*P.card ↔ Test P a g h k s := by
  unfold Test
  rcases r with r|r
  · rw [ends_iff r,flank,show k+2-1=k+1 by omega]
  have hi := r.frame.loss_eq r.sub
  rw [show k+2-1=k+1 by omega,add_mul,one_mul] at hi
  have := r.population
  rw [r.test]
  omega

theorem fringe (hu : UnitSet P) (hn : 5≤Corona.classes P)
    (he : (codes P).card+3≤2*P.card) :
    ∃ a g h k, Fringe P a g h k := by
  obtain ⟨A,M,B,α,β,o,hm⟩ := of_phases hu hn
  rw [←prod_card] at he
  have hi : Tight P A M B α β ∨ (P*P).card<2*P.card := by
    rcases o.dichotomy he with ht|ht|⟨ha,hb,hc⟩
    · exact .inl ht
    · exact .inr ht
    exact .inr (o.pair_square hm he ha hb hc)
  rcases hi with ht|hs
  · obtain ⟨a,b,x,y,w⟩ := ht.walk_of_phases hm
    exact ⟨_,_,_,_,.inr w.border⟩
  obtain ⟨a,g,h,c⟩ := (product_classification P (Corona.classes P-2+2)).mp
    ⟨hu,by omega,by omega,hs⟩
  exact ⟨_,_,_,_,.inl c⟩

def Outer (K : IntermediateField ℚ ℝ) (P : Finset ℂ) (s : ℕ) : Prop :=
  ∃ a g h k, Fringe P a g h k ∧ Compatible K h g ∧ Test P a g h k s

theorem Outer.result (r : Outer K P s) :
    UnitSet P ∧ Over K P ∧ (codes P).card+s=2*P.card := by
  obtain ⟨a,g,h,k,o,hg,ht⟩ := r
  exact ⟨o.unit,hg.over (unit_ne o.frame.anchor) o.sub,o.test.mpr ht⟩

theorem outer_iff (hb : OrderBound K t) (hn : 4*t<P.card) (hs : 3≤s) :
    (UnitSet P ∧ Over K P ∧ (codes P).card+s=2*P.card) ↔ Outer K P s := by
  refine ⟨?_,Outer.result⟩
  rintro ⟨hu,hp,he⟩
  obtain ⟨a,g,h,k,o⟩ := fringe hu (five_phases hu hp hb hn) (by omega)
  exact ⟨_,_,_,_,o,o.compatible hp (by have := hb.six;omega),o.test.mp he⟩

theorem outer_no_centre (hu : UnitSet P) (hp : Over K P) (hb : OrderBound K t)
    (ha : AntipodeFree P) (hn : 4*t<P.card) :
    2*P.card ≤ (codes (insert 0 P)).card := by
  rw [←halo_count hu]
  exact no_centre hu ha (five_phases hu hp hb hn)

end Directions.BandGap.Lift.Drop.Gram.Three
