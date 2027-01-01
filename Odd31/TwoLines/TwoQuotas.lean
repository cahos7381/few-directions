/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoSigned

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

namespace Signed

/-- The two signs over a fixed denominator give all reflected numerator
values. Each other denominator contributes one more distinct ratio,
outside the whole central range in absolute value. -/
theorem paired_den (h : Signed A B D) (hp : paired B) :
    (reflect A).card + B.card ≤ D.card+2 := by
  obtain ⟨y,hy,hy'⟩ := hp
  obtain ⟨u,hu,v,hv,hmin⟩ := h.pick
  let G := (B.erase y).erase (-y)
  let M := (reflect A).image (·/y)
  let f := fun b : ℝ => if |b| < |y| then v/b else u/b
  have hy₀ := h.nz'.ne hy
  have hm : M ⊆ D := h.middle hy hy'
  have hg : G ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have hlo (b : ℝ) (hb : b∈G) (hh : |b| < |y|) (x : ℝ) (hx : x∈reflect A) :
      |x/y| < |f b| := by
    rw [show f b=v/b from ite_eq_left hh,abs_div,abs_div]
    exact (div_le_div_of_nonneg_right (hmin _ hx).2 (abs_nonneg _)).trans_lt
      (div_lt_div_of_pos_left (abs_pos.mpr (h.nz.ne hv)) (abs_pos.mpr (h.nz'.ne (hg hb))) hh)
  have hhi (b : ℝ) (hb : b∈G) (hh : ¬|b| < |y|) (x : ℝ) (hx : x∈reflect A) :
      |f b| < |x/y| := by
    have hn : |b| ≠ |y| := by
      rw [Ne,abs_eq_abs]
      exact not_or.mpr ⟨(mem_erase.mp (mem_erase.mp hb).2).1,(mem_erase.mp hb).1⟩
    rw [show f b=u/b from ite_eq_right hh,abs_div,abs_div]
    exact (div_lt_div_of_pos_left (abs_pos.mpr (h.nz.ne hu)) (abs_pos.mpr hy₀)
      ((le_of_not_gt hh).lt_of_ne hn.symm)).trans_le
      (div_le_div_of_nonneg_right (hmin _ hx).1 (abs_nonneg _))
  have hs : G.card ≤ (D \ M).card := by
    apply card_le_card_of_injOn f
    · intro b hb
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · unfold f
        split
        · exact h.hit _ hv _ (hg hb)
        exact h.hit _ hu _ (hg hb)
      intro he
      obtain ⟨x,hx,he⟩ := mem_image.mp he
      have hh := congrArg (fun x : ℝ => |x|) he
      by_cases h' : |b| < |y|
      · exact (hlo _ hb h' _ hx).ne hh
      exact (hhi _ hb h' _ hx).ne hh.symm
    intro b hb c hc he
    by_cases h₁ : |b| < |y| <;> by_cases h₂ : |c| < |y|
    · simpa only [f,ite_eq_left h₁,ite_eq_left h₂,div_eq_mul_inv,mul_right_inj' (h.nz.ne hv),inv_inj] using he
    · exact (((hhi _ hc h₂ _ (sub_reflect _ hu)).trans
        (hlo _ hb h₁ _ (sub_reflect _ hu))).ne (congrArg _ he.symm)).elim
    · exact (((hhi _ hb h₁ _ (sub_reflect _ hu)).trans
        (hlo _ hc h₂ _ (sub_reflect _ hu))).ne (congrArg _ he)).elim
    simpa only [f,ite_eq_right h₁,ite_eq_right h₂,div_eq_mul_inv,mul_right_inj' (h.nz.ne hu),inv_inj] using he
  have hg' : G.card+2=B.card := by
    have hn : -y≠y := by intro he;apply hy₀;linarith
    have h₁ : G.card+1=(B.erase y).card := card_erase_add_one (mem_erase.mpr ⟨hn,hy'⟩)
    have h₂ := card_erase_add_one hy
    omega
  have hm' : M.card = (reflect A).card :=
    card_image_of_injective _ (fun _ _ he => (div_left_inj₀ hy₀).mp he)
  have := card_sdiff_add_card_eq_card hm
  omega

theorem paired_num (h : Signed A B D) (hp : paired A) :
    A.card + (reflect B).card ≤ D.card+2 := by
  have he := h.flip.paired_den hp
  have hc : (D.image Inv.inv).card ≤ D.card := card_image_le
  omega

end Signed

end TwoLine


end Directions.Critical
