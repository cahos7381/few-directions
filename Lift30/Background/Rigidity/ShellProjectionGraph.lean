module

public import Lift30.Background.Rigidity.ShellProjectionDirections

/-!
# The centers are a graph with only four possible secant slopes on each slice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
open Multiplicative
variable {G : Type*} [AddCommGroup G] {A B : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ} {C : Set (Grid r)} {D : Set (Space r p)}
local instance thirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {B : Finset Cube}
variable (h : partitionBy base3 B) (hB : B.card=13^2)
include h hB

theorem projected_pair (s t : F13) :
    (B.filter (fun b => b 1=s ∧ b 2=t)).card=1 := by
  have hs (k : F13) : Function.Surjective (pencil (coord 1) (coord 2) k) := by
    intro b
    refine ⟨![0,b,0],?_⟩
    change b+k*0=b
    ring
  exact h.line base3_origin base3_size hB (coord_surj 2) (coord_bad 2 (Or.inr rfl))
    hs yz_bad s t

theorem graph_form :
    ∃ f : F13 → F13 → F13, ∀ x : Cube, x∈B ↔ x 0=f (x 1) (x 2) := by
  have he (s t : F13) := card_eq_one.mp (projected_pair h hB s t)
  choose g hg using he
  refine ⟨fun s t => g s t 0,fun x => ?_⟩
  have hh : g (x 1) (x 2)∈B ∧ g (x 1) (x 2) 1=x 1 ∧ g (x 1) (x 2) 2=x 2 := by
    have hm := mem_singleton_self (g (x 1) (x 2))
    rw [←hg] at hm
    exact mem_filter.mp hm
  constructor
  · intro hx
    have hv : x=g (x 1) (x 2) := by rw [←mem_singleton,←hg,mem_filter];exact ⟨hx,rfl,rfl⟩
    exact congrFun hv 0
  intro hx
  have hv : x=g (x 1) (x 2) := by
    funext i
    fin_cases i
    · exact hx
    · exact hh.2.1.symm
    exact hh.2.2.symm
  exact hv.symm ▸ hh.1

omit h hB in
def narrow (f : F13 → F13) :=
  ∀ x y d, x≠y → f x+d*x=f y+d*y → d∈slopes

variable {f : F13 → F13 → F13} (hf : ∀ x : Cube, x∈B ↔ x 0=f (x 1) (x 2))
include hf

theorem graph_row (b : F13) : narrow (fun a => f a b) := by
  intro a c s hn he
  have ha : ![f a b,a,b]∈B := (hf _).mpr rfl
  have hc : ![f c b,c,b]∈B := (hf _).mpr rfl
  obtain ⟨t,ht⟩ := h.direction base3_origin base3_size hB (coord_surj 2)
    (coord_bad 2 (Or.inr rfl)) (all_lin3 s) ha hc (fun h => hn (congrFun h 1)) he rfl
  exact (injective_slopes ht).1

theorem graph_col (a : F13) : narrow (f a) := by
  intro b c t hn he
  have hb : ![f a b,a,b]∈B := (hf _).mpr rfl
  have hc : ![f a c,a,c]∈B := (hf _).mpr rfl
  have hs (s : F13) : Function.Surjective (pencil (pencil (coord 0) (coord 2) t) (coord 1) s) :=
    by rw [reorder];exact all_lin3 s t
  obtain ⟨s,ht⟩ := h.direction base3_origin base3_size hB (coord_surj 1)
    (coord_bad 1 (Or.inl rfl)) hs hb hc (fun h => hn (congrFun h 2)) he rfl
  rw [reorder] at ht
  exact (injective_slopes ht).2

end Shell.Flow

end Directions
