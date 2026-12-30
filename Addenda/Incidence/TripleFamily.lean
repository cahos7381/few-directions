module

public import Addenda.Incidence.TripleBuild

/-!
# Parameters outside the bounded-order window
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

/-- The parameter filter is stable under cube-root rotations. -/
structure Cut where
  test : ℂ → ℂ → Prop
  clear : ∀ {x p}, test x p → free x p
  stable : ∀ {x y p}, test x p → y^3 = x^3 → test y p

def broad : Cut :=
  ⟨fun x p => ¬bounded x p 420, fun h e => h (e.raise (by decide)),
    fun h e g => h ((bounded_cube (by decide) e).mp g)⟩

variable {C : Cut}

def seeds (A : Finset ℂ) (p : ℂ) (F : ℂ → ℂ → Finset ℂ) (cut : Cut := broad) :=
  A.filter fun a => cut.test a p ∧ F p a ⊆ A

def family (A : Finset ℂ) (p : ℂ) (F : ℂ → ℂ → Finset ℂ) (cut : Cut := broad) :=
  (seeds A p F cut).image (F p)

variable {F : ℂ → ℂ → Finset ℂ}

theorem mem_seeds : x ∈ seeds A p F C ↔ x ∈ A ∧ C.test x p ∧ F p x ⊆ A := by
  simp only [seeds,mem_filter]

theorem mem_family : X ∈ family A p F C ↔ ∃ a ∈ seeds A p F C, F p a = X := mem_image

theorem spin_ne_self (hf : free a p) (ha : a ≠ 0) (hp : p ≠ 0) : spin p a ≠ a :=
  fun e => hf.spin_ne ha hp (congrArg (·^6) e)

theorem tri_image (ha : a ≠ 0) (hx : x ∈ triangle a) : triangle x = triangle a := by
  have hn : x ≠ 0 := by
    intro e
    have := tri_pow hx
    rw [e,zero_pow (by decide : 3 ≠ 0)] at this
    exact pow_ne_zero 3 ha this.symm
  let B := triangle x ∪ triangle a
  have hb : 0 ∉ B := by
    intro e
    rcases mem_union.mp e with e|e
    · exact pow_ne_zero 3 hn (by rw [←tri_pow e];norm_num)
    exact pow_ne_zero 3 ha (by rw [←tri_pow e];norm_num)
  have ht : B ⊆ B.filter (fun z => z^3 = a^3) := by
    intro z h
    refine mem_filter.mpr ⟨h,?_⟩
    rcases mem_union.mp h with h|h
    · exact (tri_pow h).trans (tri_pow hx)
    exact tri_pow h
  have he := (card_le_card ht).trans (fibres (by decide) hb _)
  have hx' : triangle x = B := eq_of_subset_of_card_le subset_union_left (by rw [tri_size hn];exact he)
  have ha' : triangle a = B := eq_of_subset_of_card_le subset_union_right (by rw [tri_size ha];exact he)
  exact hx'.trans ha'.symm

theorem first_rotate (ha : a ≠ 0) (hx : x ∈ triangle a) : first p x = first p a := by
  rw [first,first,spin,tri_pow hx,tri_image ha hx,spin]

structure Grid (O A : Finset ℂ) (u : ℂ) (h : ℕ) : Prop where
  pair : Pair O A u (-u)
  large : 7 ≤ A.card
  pos : 0 < h
  even : Even h
  sub : A ⊆ roots h
  old : code u ∈ roots h

theorem Grid.scene (g : Grid O A u h) (hx : X ∈ remainder A u) : Scene O A X u h :=
  ⟨g.pair,g.large,g.pos,g.even,g.sub,g.old,hx⟩

namespace Grid
variable (g : Grid O A u h)
include g

theorem nz (hx : x ∈ A) : x ≠ 0 := unit_ne (g.pair.unit _ hx)
theorem code_nz : code u ≠ 0 := unit_ne (roots_unit g.pos g.old)

theorem one (ha : a ∈ seeds A (code u) first C) :
    Scene O A (first (code u) a) u h ∧
    pivot (first (code u) a) (code u) (spin (code u) a) := by
  obtain ⟨ha,hf,hs⟩ := mem_seeds.mp ha
  have := make_first g.pair (by have := g.large;omega) ha (C.clear hf) hs
  exact ⟨g.scene this.1,this.2⟩

theorem two (ha : a ∈ seeds A (code u) second C) :
    Scene O A (second (code u) a) u h ∧ pivot (second (code u) a) (code u) a := by
  obtain ⟨ha,hf,hs⟩ := mem_seeds.mp ha
  have := make_second g.pair (by have := g.large;omega) ha (C.clear hf) hs
  exact ⟨g.scene this.1,this.2⟩

end Grid

end Triple

end Trace

end Directions
