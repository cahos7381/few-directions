/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountSizes
public import Fourteen.InfiniteTen

/-!
# Classification from eleven inputs and the failure of finiteness at ten
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

/-- A finite list of admissible representatives, one per equivalence class. -/
def ClassCount (P : Finset ℂ → Prop) (R : Finset ℂ → Finset ℂ → Prop) (n : ℕ) : Prop :=
  ∃ U : Finset (Finset ℂ), U.card = n ∧ (∀ A ∈ U, P A) ∧
    ∀ A, P A → ∃! B, B ∈ U ∧ R A B

namespace Count

variable {gal : Bool} {w : ℂ} {d n : ℕ}

theorem classes (hd : d≤4) (hn : (book gal d).card = n) :
    ClassCount (Within (14-d)) (Rel gal) n := by
  have hw := Apex.edge_root (by decide : 0 < 60)
  let w := Apex.edge 60
  let U := (book gal d).image (showCode w)
  have hi : Set.InjOn (showCode w) ↑(book gal d) := by
    intro a ha b hb he
    exact unique hw hd ha hb (by rw [show w = Apex.edge 60 from rfl] at he;rw [he];exact Rel.refl ..)
  refine ⟨U,(card_image_of_injOn hi).trans hn,?_,?_⟩
  · intro A hA
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    exact valid hw ha
  intro A hA
  obtain ⟨a,ha,he⟩ := all hw hd gal hA
  refine ⟨_,⟨mem_image_of_mem _ ha,he⟩,?_⟩
  rintro B ⟨hB,h⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
  exact congrArg (showCode w) (unique hw hd hb ha (h.symm.trans he))

theorem pair {m : ℕ} (hd : d≤4) (hn : (book false d).card=n) (hm : (book true d).card=m) :
    ClassCount (Within (14-d)) Projective n ∧ ClassCount (Within (14-d)) Semilinear m := by
  have h₁ : Rel false = Projective := by funext A B;exact propext plain
  have h₂ : Rel true = Semilinear := by funext A B;exact propext semi
  rw [←h₁,←h₂]
  exact ⟨classes hd hn,classes hd hm⟩

end Count

/-- The entire classification for eleven through fourteen, and the
extendible part of size ten. -/
theorem class_counts :
    (ClassCount (Admissible 14) Projective 5 ∧ ClassCount (Admissible 14) Semilinear 2) ∧
    (ClassCount (Admissible 13) Projective 20 ∧ ClassCount (Admissible 13) Semilinear 7) ∧
    (ClassCount (Admissible 12) Projective 140 ∧ ClassCount (Admissible 12) Semilinear 37) ∧
    (ClassCount (Admissible 11) Projective 470 ∧ ClassCount (Admissible 11) Semilinear 111) ∧
    (ClassCount (Within 10) Projective 1330 ∧ ClassCount (Within 10) Semilinear 292) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := Count.sizes
  rw [admissible_iff_within (by decide : 11≤14),admissible_iff_within (by decide : 11≤13),
    admissible_iff_within (by decide : 11≤12),admissible_iff_within (by decide : 11≤11)]
  exact ⟨Count.pair (by decide) a b,Count.pair (by decide) c d,
    Count.pair (by decide) e f,Count.pair (by decide) g h,Count.pair (by decide) i j⟩

theorem no_ten_count (n : ℕ) :
    ¬ ClassCount (Admissible 10) Projective n ∧ ¬ ClassCount (Admissible 10) Semilinear n := by
  have h (U : Finset (Finset ℂ)) : ∃ A, Admissible 10 A ∧ ∀ B ∈ U, ¬ Semilinear A B := by
    obtain ⟨A,F,hf,hg,he,hc,hu⟩ := TracePole.no_finite_list U
    exact ⟨A,⟨hc,F,hf,hg,by rw [he]⟩,hu⟩
  constructor
  · rintro ⟨U,_,_,hu⟩
    obtain ⟨A,ha,he⟩ := h U
    obtain ⟨B,⟨hb,hp⟩,_⟩ := hu A ha
    exact he B hb (Count.semi.mp (Count.Rel.of_projective hp))
  rintro ⟨U,_,_,hu⟩
  obtain ⟨A,ha,he⟩ := h U
  obtain ⟨B,⟨hb,hp⟩,_⟩ := hu A ha
  exact he B hb hp

end Fourteen
