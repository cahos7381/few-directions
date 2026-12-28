module

public import Directions.NearMinimum.WireOrder

/-!
# A partial matching at each direction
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
    {n m k r i j l u v w h g b₀ s e N M K : ℕ}

structure Edge (P : Finset ℂ) (i : ℕ) (p q : ℂ) : Prop where
  fst : p∈P
  snd : q∈P
  ne : p≠q
  at_tick : tick P p q=i

theorem Edge.flip (h : Edge P i p q) : Edge P i q p :=
  ⟨h.snd,h.fst,h.ne.symm,(tick_symm ..).trans h.at_tick⟩

theorem Edge.index (h : Edge P i p q) (h' : Edge P j p q) : i=j :=
  h.at_tick.symm.trans h'.at_tick

theorem Edge.mem (h : Edge P i p q) : slope p q∈slopeSet P :=
  mem_image_of_mem chart (code_sub_mem h.snd h.fst h.ne.symm)

theorem Edge.same (h : Edge P i p q) (h' : Edge P i x y) : slope p q=slope x y :=
  rank_inj _ h.mem h'.mem (h.at_tick.trans h'.at_tick.symm)

theorem Edge.bound (h : Edge P i p q) : i<(slopeSet P).card :=
  h.at_tick ▸ rank_lt h.mem

def active (P : Finset ℂ) (i : ℕ) (p : ℂ) : Prop := ∃ q, Edge P i p q

def next (P : Finset ℂ) (i : ℕ) (p : ℂ) : ℂ :=
  if h : active P i p then h.choose else p

theorem active.next (he : active P i p) : Edge P i p (Wiring.next P i p) := by
  rw [Wiring.next,dite_eq_left he]
  exact he.choose_spec

theorem next_mem (hp : p∈P) (i : ℕ) : next P i p∈P := by
  by_cases h : active P i p
  · exact h.next.snd
  rwa [next,dite_eq_right h]

namespace Regular
variable (hP : Regular P)
include hP

theorem fan_edge (he : Edge P i p q) : wrap (slope p q)=code (q-p) := by
  rcases lt_or_gt_of_ne (hP.re_ne he.fst he.snd he.ne) with h|h
  · exact slope_code h
  rw [slope_symm,slope_code h,code_sub_swap]

theorem parallel (he : Edge P i p q) (hf : Edge P i x y) : det (q-p) (y-x)=0 :=
  (code_eq_iff_det (sub_ne_zero.mpr he.ne.symm) (sub_ne_zero.mpr hf.ne.symm)).mp
    (by rw [←hP.fan_edge he,←hP.fan_edge hf,he.same hf])

theorem unique (he : Edge P i p q) (hf : Edge P i p y) : q=y :=
  hP.gen.fan_injective he.fst (erase_subset p P) (notMem_erase _ _)
    (mem_erase.mpr ⟨he.ne.symm,he.snd⟩) (mem_erase.mpr ⟨hf.ne.symm,hf.snd⟩)
    (by rw [fan,fan,←hP.fan_edge he,←hP.fan_edge hf,he.same hf])

theorem edge_next (he : Edge P i p q) : next P i p=q := hP.unique (active.next ⟨_,he⟩) he

theorem reverse (i : ℕ) (p : ℂ) : next P i (next P i p)=p := by
  by_cases h : active P i p
  · exact hP.edge_next h.next.flip
  simp [next,h]

theorem next_inj (i : ℕ) : Function.Injective (next P i) :=
  Function.LeftInverse.injective (show Function.LeftInverse (next P i) (next P i) from hP.reverse i)

end Regular

end Wiring

end Directions
