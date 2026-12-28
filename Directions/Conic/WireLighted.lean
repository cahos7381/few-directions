module

public import Directions.Conic.WireSteady

/-!
# Every long secure run lights almost all of its partner vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation Pencil
variable {H : Coeff} {Q : ℕ → ℂ} {F : ℕ → ℝ} {b₁ b₂ : Bool} {α β : ℝ} {f : Branch}

structure Run (P X : Finset ℂ) (p : ℂ) (s r : ℕ) (Q : ℕ → ℂ) (α β γ : ℝ) : Prop where
  full : Full P X
  origin : p∈X
  ordered : ∀ i≤r+193, Edge P (s+i) p (Q i)
  distinct : Distinct X Q (r+193)
  law : Law Q (r+192) γ
  fill : Flood P X (proj α β) Q (r+193)
  nz : β≠0

theorem Regular.run (hP : Regular P) (h : Secure P s (r+193) p) (ht : Tied P s p X) :
    ∃ α β γ, Run P X p (s+1) r (route P s p) α β γ := by
  obtain ⟨α,β,hn,hf⟩ := hP.flood h ht
  have hs := hP.sliding h.1 ht (by omega : r+193<r+193+2)
  have hg := hP.gen.mono ht.full.sub
  have hc := hs.chord hg ht.full.conic (by have := hs.toDistinct.size;omega)
  obtain ⟨γ,hr⟩ := hc.law (n:=r+192) hg hs.toDistinct (by omega)
  refine ⟨α,β,γ,ht.full,ht.root,?_,hs.toDistinct,hr,hf,hn⟩
  intro i hi
  rw [show s+1+i=s+i+1 by omega]
  exact (hP.routing h.1 ht (by omega : i<r+193+2)).2

variable {γ : ℝ}

namespace Run
variable (chain : Run P X p s r Q α β γ) (hP : Regular P)
include chain

theorem angles : Sorted (slope p ∘ Q) (r+193) :=
  fun i j hij hj => (chain.ordered i (by omega)).tick_lt (chain.ordered j hj) (by omega)

include hP

theorem light (hi : i<r) (hs : Shield (formula P X) p (slope p ∘ Q) i)
    (hr : Straight (win (re ∘ Q) i))
    (hb : Steady (dif (win (proj α β ∘ Q) i))) :
    Q (i+96)∈lamps P X := by
  have hd := chain.distinct.shift (by omega : i+193≤r+193)
  have hh := chain.law.restrict (by omega : i+192≤r+192)
  obtain ⟨hy,hf⟩ := chain.fill.localize (by omega : i+193≤r+193)
  have he (j) (hj : j≤193) : Edge P (s+i+j) p (win Q i j) := by
    rw [Nat.add_assoc]
    exact chain.ordered (i+j) (by omega)
  exact mem_filter.mpr ⟨chain.distinct.mem _ (by omega),Q (i+97),chain.distinct.mem _ (by omega),
    mark_window chain.full hd hh chain.nz hy hb hf hr,branch_guard hP chain.full chain.origin hd he hs⟩

theorem dark :
    ((range r).filter fun i => Q (i+96)∉lamps P X).card≤2890 := by
  have hp : ∀ i≤r+192, 0<dif (proj α β ∘ Q) i := fun i hi => chain.fill.1 _ (by omega)
  have hf : Rec (dif (re ∘ Q)) γ (r+192) := by
    have he : proj 1 0 = re := by ext z;simp [proj]
    rw [←he]
    exact chain.law _ _
  have hn (i) (hi : i≤r+192) : dif (re ∘ Q) i≠0 := by
    apply sub_ne_zero.mpr
    exact hP.re_ne (chain.full.sub (chain.distinct.mem (i+1) (by omega)))
      (chain.full.sub (chain.distinct.mem i (by omega))) (chain.distinct.ne (by omega) (by omega))
  have ha := straight_many hf (chain.law α β) hp hn
  have hb := steady_many (chain.law α β) (chain.law α β) hp
  have hc := unshielded chain.angles (formula P X) p
  apply le_trans _ (Nat.add_le_add hc (Nat.add_le_add ha hb))
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add le_rfl (card_union_le ..)))
  apply card_le_card
  intro i hi
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  by_contra he
  simp only [mem_union,mem_filter,hi,true_and,not_or,not_not] at he
  exact hh (chain.light hP (mem_range.mp hi) he.1 he.2.1 he.2.2)

theorem many : r≤(lamps P X).card+2890 := by
  let A := (range r).filter fun i => Q (i+96)∈lamps P X
  have hu : A.card≤(lamps P X).card := by
    apply card_le_card_of_injOn (fun i => Q (i+96)) (fun _ hi => (mem_filter.mp hi).2)
    intro i hi j hj he
    have hi := mem_range.mp (mem_filter.mp hi).1
    have hj := mem_range.mp (mem_filter.mp hj).1
    exact Nat.add_right_cancel (chain.distinct.sep (i+96) (by omega) (j+96) (by omega) he)
  have he := card_filter_add_card_filter_not (s:=range r) fun i => Q (i+96)∈lamps P X
  rw [card_range] at he
  exact he.ge.trans (Nat.add_le_add hu (chain.dark hP))

end Run

end Wiring

end Directions
