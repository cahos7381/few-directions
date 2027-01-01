/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemWitness
public import Odd31.Order.OrderBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Recovering contact and betweenness from the order type. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {g : ℂ → ℂ} {x y z r : ℂ} {a b c d : ℝ}

def Oriented (P Q : Finset ℂ) (g : ℂ → ℂ) : Prop :=
  Set.InjOn g ↑P ∧ P.image g = Q ∧ ∃ k : ℤ, k*k=1 ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, signReal (turn x y z) = k * signReal (turn (g x) (g y) (g z))

theorem oriented_of_same (h : SameOrder P Q) : ∃ g, Oriented P Q g := by
  obtain ⟨f,k,hk,hf⟩ := h
  let g (x : ℂ) := if hx : x ∈ P then (f ⟨x,hx⟩).val else 0
  have he (x : ℂ) (hx : x ∈ P) : g x = (f ⟨x,hx⟩).val := dite_eq_left hx
  refine ⟨g,?_,?_,k,hk,?_⟩
  · intro x hx y hy hh
    rw [he x hx,he y hy] at hh
    exact congrArg Subtype.val (f.injective (Subtype.ext hh))
  · ext y
    constructor
    · intro hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      rw [he _ hx]
      exact (f ⟨x,hx⟩).property
    intro hy
    obtain ⟨⟨x,hx⟩,h⟩ := f.surjective ⟨y,hy⟩
    exact mem_image.mpr ⟨x,hx,(he _ hx).trans (congrArg Subtype.val h)⟩
  intro x hx y hy z hz
  rw [he _ hx,he _ hy,he _ hz]
  exact hf ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩

theorem Oriented.zero (h : Oriented P Q g) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) :
    turn x y z = 0 ↔ turn (g x) (g y) (g z) = 0 := by
  obtain ⟨k,hk,hf⟩ := h.2.2
  have hn : k ≠ 0 := by rintro rfl;contradiction
  rw [←signReal_zero,hf _ hx _ hy _ hz,mul_eq_zero,or_iff_right hn,signReal_zero]

theorem sign_mul (a b : ℝ) : signReal (a*b) = signReal a * signReal b := by
  rcases lt_trichotomy a 0 with ha|ha|ha <;>
    rcases lt_trichotomy b 0 with hb|hb|hb <;>
    first
    | rw [signReal_pos.mpr (mul_pos ha hb),signReal_pos.mpr ha,signReal_pos.mpr hb,one_mul]
    | rw [signReal_pos.mpr (mul_pos_of_neg_of_neg ha hb),signReal_neg.mpr ha,
        signReal_neg.mpr hb,neg_mul_neg,one_mul]
    | rw [signReal_neg.mpr (mul_neg_of_neg_of_pos ha hb),signReal_neg.mpr ha,
        signReal_pos.mpr hb,mul_one]
    | rw [signReal_neg.mpr (mul_neg_of_pos_of_neg ha hb),signReal_pos.mpr ha,
        signReal_neg.mpr hb,one_mul]
    | solve | simp [ha,signReal]
    | solve | simp [hb,signReal]

theorem Oriented.product (h : Oriented P Q g) (hx : x ∈ P) (hy : y ∈ P)
    (hz : z ∈ P) (hr : r ∈ P) :
    signReal (turn x y z * turn x y r) =
      signReal (turn (g x) (g y) (g z) * turn (g x) (g y) (g r)) := by
  obtain ⟨k,hk,hf⟩ := h.2.2
  rw [sign_mul,sign_mul,hf _ hx _ hy _ hz,hf _ hx _ hy _ hr,mul_mul_mul_comm,hk,one_mul]

theorem off (hp : Critical P) (hxy : x ≠ y) : ∃ r ∈ P, turn x y r ≠ 0 := by
  by_contra! h
  apply hp.noncol
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨x,y-x,?_⟩
  intro z hz
  rcases eq_or_ne z x with rfl|hn
  · exact ⟨0,by simp⟩
  have hx := sub_ne_zero.mpr hn
  have hy := sub_ne_zero.mpr hxy.symm
  obtain ⟨t,ht⟩ := (code_eq_iff hx hy).mp ((code_eq_iff_det hy hx).mpr (h z hz)).symm
  exact ⟨t,by rw [ht];change z=z-x+x;abel⟩

theorem separate (r x y : ℂ) (t : ℝ) :
    turn r (x+t • (y-x)) x * turn r (x+t • (y-x)) y =
      t*(t-1)*turn x y r ^ 2 := by
  have ha : turn r (x+t • (y-x)) x = -t * turn x y r := by
    simp only [turn,det,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have hb : turn r (x+t • (y-x)) y = (1-t)*turn x y r := by
    simp only [turn,det,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [ha,hb]
  ring

theorem betweenness (hxy : x ≠ y) (hr : turn x y r ≠ 0) :
    z ∈ openSegment ℝ x y ↔ turn x y z = 0 ∧ turn r z x * turn r z y < 0 := by
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨t,⟨ht,hu⟩,rfl⟩
    refine ⟨?_,?_⟩
    · rw [turn,add_sub_cancel_left,det_smul_right,det_self,mul_zero]
    rw [separate]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht (sub_neg.mpr hu)) (sq_pos_of_ne_zero hr)
  rintro ⟨ht,hn⟩
  have hz : z-x ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hn
    simp [turn] at hn
  have hy := sub_ne_zero.mpr hxy.symm
  obtain ⟨t,he⟩ := (code_eq_iff hz hy).mp ((code_eq_iff_det hy hz).mpr ht).symm
  have hu : x+t • (y-x) = z := by rw [he,add_sub_cancel]
  refine ⟨t,?_,hu⟩
  rw [←hu,separate] at hn
  rcases mul_neg_iff.mp (neg_of_mul_neg_left hn (sq_nonneg _)) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨h₁,sub_neg.mp h₂⟩
  linarith

theorem Oriented.between (h : Oriented P Q g) (hp : Critical P)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hxy : x ≠ y) :
    z ∈ openSegment ℝ x y ↔ g z ∈ openSegment ℝ (g x) (g y) := by
  obtain ⟨r,hr,ho⟩ := off hp hxy
  have hf := (h.zero hx hy hr).not.mp ho
  have hn : g x ≠ g y := fun hh => hxy (h.1 hx hy hh)
  rw [betweenness hxy ho,betweenness hn hf,h.zero hx hy hz,←signReal_neg,
    h.product hr hz hx hy,signReal_neg]

end System


end Directions.Critical
