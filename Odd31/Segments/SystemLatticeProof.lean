/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemLattice
public import Odd31.Segments.SystemMissing

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Checking upper and lower certificates for integral point sets. -/

namespace System

namespace Lattice

variable {L : List Pt} {A : Finset Edge} {n k : ℕ} {p : Clique.Plan}

theorem represent_clique (h : Partial (points L) A) :
    ∃ B : Finset Bar, B.card = A.card ∧ Clique.IsClique adj B ∧ Clique.Covers B (vertices L) := by
  have hex : ∀ a : A, ∃ b ∈ vertices L, RepresentsBar a.val b :=
    fun a => exists_bar (h.primitive _ a.property)
  choose g hg hs using hex
  have hi : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    apply h.injective a.property b.property
    rw [←(hs a).color_eq,←(hs b).color_eq,he]
  refine ⟨A.attach.image g,by rw [card_image_of_injective _ hi,card_attach],?_,?_⟩
  · intro x hx y hy hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    apply (hs a).allowed (hs b) (h.primitive _ a.property) (h.primitive _ b.property)
    exact ⟨fun he => hn (congrArg g (Subtype.ext (h.injective a.property b.property he))),
      h.compatible _ a.property _ b.property⟩
  intro b hb
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  exact hg _

theorem upper (hv : Clique.verify (decode L) adj p k (vertices L) = true)
    (h : HasSize (points L) n) : n ≤ k := by
  obtain ⟨A,ha,rfl⟩ := h
  obtain ⟨B,hb,hc,hd⟩ := represent_clique ha
  rw [←hb]
  exact Clique.sound hc hd hv

def useful (L : List Pt) (a : Bar) :=
  L.contains a.1 && L.contains a.2 && a.1 != a.2 && visible L a

def pairwiseOK : List Bar → Bool
  | [] => true
  | a::B => B.all (adj a) && pairwiseOK B

def valid (L : List Pt) (R : List ℕ) :=
  let B := R.map (decode L)
  B.all (useful L) && pairwiseOK B

theorem useful_ok {a : Bar} (hu : useful L a = true) : Primitive (points L) (edge a) := by
  simp only [useful,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at hu
  have hn : (edge a).1 ≠ (edge a).2 := by
    intro he
    apply hu.1.2
    apply Prod.ext
    · exact_mod_cast (show (a.1.1:ℝ) = (a.2.1:ℝ) from congrArg Complex.re he)
    exact_mod_cast (show (a.1.2:ℝ) = (a.2.2:ℝ) from congrArg Complex.im he)
  exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hu.1.1.1,rfl⟩),
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hu.1.1.2,rfl⟩),hn,
    (visible_iff hn).mp hu.2⟩

theorem lower {R : List ℕ} (hv : valid L R = true) : HasSize (points L) R.length := by
  have hs := Bool.and_eq_true_iff.mp hv
  have hp (e : Bar) (he : e ∈ R.map (decode L)) : Primitive (points L) (edge e) :=
    useful_ok (List.all_eq_true.mp hs.1 _ he)
  rw [←List.length_map (f:=decode L),←List.length_map (f:=edge)]
  apply HasSize.of_list
  · intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact hp _ he
  apply List.pairwise_map.mpr
  have hh (B : List Bar) (hm : pairwiseOK B = true) :
      B.Pairwise (fun x y => adj x y = true) := by
    induction B with
    | nil => simp
    | cons x B ih =>
      rw [pairwiseOK,Bool.and_eq_true] at hm
      exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp hm.1,ih hm.2⟩
  exact (hh _ hs.2).imp_of_mem fun he hf =>
    (adj_iff (hp _ he).2.2.1 (hp _ hf).2.2.1).mp

end Lattice

end System


end Directions.Critical
