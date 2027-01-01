/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoIndex
public import Odd31.Order.OrderClassify

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! For a fixed ordinary order bijection of two critical sets, existence
of any chord equivalence forces the given bijection itself to preserve
all directed chord signs with its given sign. -/

open Atlas Directions.Critical.System OrderTypes

variable {P Q : Finset ℂ} {f : ℂ → ℂ} {k : ℤ}

namespace Symmetry

def Aligned (P : Finset ℂ) (f : ℂ → ℂ) (k : ℤ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
    signReal (det (f b-f a) (f d-f c)) = k * signReal (det (b-a) (d-c))

theorem Signed.by_affine (h : Signed P Q f k) (hp : Critical P)
    {F : PlaneMap} (he : ∀ x ∈ P, f x=F x) : Aligned P f k := by
  obtain ⟨a,ha,_⟩ := off hp zero_ne_one
  obtain ⟨b,hb,hb'⟩ := off hp (show a≠a+1 by simp)
  have hn : a ≠ b := by rintro rfl;simp [turn,det] at hb'
  obtain ⟨c,hc,ht⟩ := off hp hn
  have hh := h.reverse ha hb hc
  rw [he _ ha,he _ hb,he _ hc,turn,chord] at hh
  have hk : parity F = k := mul_right_cancel₀ (signReal_zero.not.mpr ht) hh
  intro x hx y hy z hz w hw
  rw [he _ hx,he _ hy,he _ hz,he _ hw,chord,hk]

theorem Signed.permuted (h : Signed P P f k) (hp : Critical P) : Aligned P f k := by
  obtain ⟨_,he⟩ := odd_order_rigid hp h
  exact h.by_affine hp he

def Signed.equiv (h : Signed P Q f k) : P ≃ Q :=
  Equiv.ofBijective (fun x : P => (⟨f x,h.maps x.property⟩ : Q)) (by
    constructor
    · intro x y he
      exact Subtype.ext (h.injects x.property y.property (congrArg Subtype.val he))
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,he⟩ := h.oriented.onto hy
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩)

theorem Signed.of_keeps (h : Signed P Q f k) (he : Keeps P f) : ParallelOrder P Q :=
  ⟨h.equiv,k,h.unit,fun a b c => h.triple _ a.property _ b.property _ c.property,
    fun a b c d => he _ a.property _ b.property _ c.property _ d.property⟩

theorem Signed.keeps (h : Signed P Q f k) (he : Aligned P f k) : Keeps P f := by
  have hn : k ≠ 0 := by rcases units h.unit with rfl|rfl <;> decide
  intro a ha b hb c hc d hd
  rw [←signReal_zero,←signReal_zero,he _ ha _ hb _ hc _ hd,mul_eq_zero,or_iff_right hn]

theorem Signed.chord_map (h : Signed P Q f k) (hp : Critical P) (hs : ChordOrder P Q) :
    Aligned P f k := by
  obtain ⟨g,l,hl,hg⟩ := hs
  let u (x : ℂ) := if hx : x ∈ P then (g.symm (h.equiv ⟨x,hx⟩)).val else 0
  have eu (x : ℂ) (hx : x ∈ P) : u x = (g.symm (h.equiv ⟨x,hx⟩)).val := dite_eq_left hx
  have hu (x : ℂ) (hx : x ∈ P) : u x ∈ P := by
    rw [eu x hx];exact Subtype.property _
  have gu (x : ℂ) (hx : x ∈ P) : (g ⟨u x,hu x hx⟩).val = f x := by
    have hv : (⟨u x,hu x hx⟩ : P) = g.symm (h.equiv ⟨x,hx⟩) := Subtype.ext (eu x hx)
    rw [hv,Equiv.apply_symm_apply]
    rfl
  have eq (a : ℂ) (ha : a ∈ P) (b : ℂ) (hb : b ∈ P)
      (c : ℂ) (hc : c ∈ P) (d : ℂ) (hd : d ∈ P) :
      signReal (det (u b-u a) (u d-u c)) = l*signReal (det (f b-f a) (f d-f c)) := by
    have he := hg ⟨_,hu a ha⟩ ⟨_,hu b hb⟩ ⟨_,hu c hc⟩ ⟨_,hu d hd⟩
    rw [gu a ha,gu b hb,gu c hc,gu d hd] at he
    exact he
  have hj : Signed P P u (k*l) := by
    have hi : Set.InjOn u ↑P := by
      intro x hx y hy he
      rw [eu _ hx,eu _ hy] at he
      exact congrArg Subtype.val (h.equiv.injective (g.symm.injective (Subtype.ext he)))
    refine ⟨hi,eq_of_subset_of_card_le (image_subset_iff.mpr hu)
      (by rw [card_image_of_injOn hi]),by rw [mul_mul_mul_comm,h.unit,hl,one_mul],?_⟩
    intro a ha b hb c hc
    rw [h.triple _ ha _ hb _ hc,turn,turn,eq a ha b hb a ha c hc,←mul_assoc, mul_assoc k,
      hl,mul_one]
  intro a ha b hb c hc d hd
  have he := hj.permuted hp a ha b hb c hc d hd
  rw [eq a ha b hb c hc d hd,mul_comm k l,mul_assoc] at he
  exact mul_left_cancel₀ (show l ≠ 0 by rintro rfl;contradiction) he

end Symmetry

open Directions.Critical.Symmetry

theorem odd_isomorphism_chord_iff (hp : Critical P) (hq : Critical Q)
    (h : Signed P Q f k) : Aligned P f k ↔ Keeps P f :=
  ⟨h.keeps,fun he => h.chord_map hp ((odd_parallel_chord_iff hp hq).mp (h.of_keeps he))⟩

theorem odd_isomorphism_affine_iff (hp : Critical P) (hf : Oriented P Q f) :
    (∃! F : PlaneMap, P.image F=Q ∧ ∀ x ∈ P, f x=F x) ↔
      ∃ G : PlaneMap, P.image G=Q := by
  constructor
  · rintro ⟨F,⟨he,_⟩,_⟩
    exact ⟨F,he⟩
  rintro ⟨G,hG⟩
  obtain ⟨hi,he,k,hk,ht⟩ := hf
  have h : Signed P Q f k := ⟨hi,he,hk,ht⟩
  obtain ⟨A,hA⟩ := odd_order_rigid hp (h.comp (plane hG).inverse)
  have hj (x : ℂ) (hx : x ∈ P) : f x = (A.trans G) x := by
    simpa only [Function.comp_apply,AffineEquiv.trans_apply,AffineEquiv.apply_symm_apply]
      using congrArg G (hA x hx)
  refine ⟨A.trans G,⟨(image_congr hj).symm.trans he,hj⟩,?_⟩
  exact fun _ hF => affine_ext hp (fun x hx => (hF.2 x hx).symm.trans (hj x hx))

end Directions.Critical
