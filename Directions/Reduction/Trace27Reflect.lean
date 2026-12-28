module

public import Directions.Reduction.Trace27Ordered

/-!
# Central reflection preserves the geometric estimate for the same internal team
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Wiring Wiring.Sectors
open scoped Classical

variable {s w : ℝ} {P W A B : Finset ℂ} {x y o : ℂ} {D q L h N : ℕ}

def flip (P : Finset ℂ) := P.image Neg.neg

theorem flip_affine (P : Finset ℂ) :
    flip P = P.image (multiplyBy (-1) (by norm_num)) := by
  have he : (fun p : ℂ => -p) = ⇑(multiplyBy (-1) (by norm_num)) := by
    ext p
    rw [multiplyBy_apply,neg_one_mul]
  exact congrArg (fun f => P.image f) he

theorem flip_card (P : Finset ℂ) : (flip P).card = P.card :=
  Finset.card_image_of_injective _ neg_injective

theorem flip_mono (h : W ⊆ P) : flip W ⊆ flip P := Finset.image_mono _ h

theorem GeneralSample.flip_sample (hp : GeneralSample P N) : GeneralSample (flip P) N := by
  constructor
  · constructor
    · rw [flip_affine]
      exact hp.regular.gen.image_affine _
    · intro x hx y hy hxy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      simp only [Complex.neg_re,neg_inj] at hxy
      rw [hp.regular.sep hu hv hxy]
  · rw [flip_card]
    exact hp.size
  · rw [flip_card,flip_affine,card_lines_affine]
    exact hp.few
  · rw [flip_affine]
    exact fun h => hp.thin (ViewPencils.pull_chief _ h)

theorem flip_codes (P : Finset ℂ) : codes (flip P) ⊆ codes P := by
  intro z hz
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact mem_codes.mpr ⟨u,hu,v,hv,fun h => hxy (congrArg Neg.neg h),
    by rw [show -u - -v = -(u-v) by ring,code_neg]⟩

theorem flip_labels (P : Finset ℂ) (s w : ℝ) :
    (closedLabels (flip P) s w).card ≤ (closedLabels P s w).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_mono _ (flip_codes P)))

theorem flip_strip (o x y : ℂ) (s w : ℝ) :
    (axis (-o) (-x),axis (-o) (-y)) ∈ stripDirections s w ↔
      (axis o x,axis o y) ∈ stripDirections s w := by
  simp only [axis,stripDirections,mem_ofPred_eq,intercept,Complex.neg_re,Complex.neg_im]
  rw [show -x.re - -o.re - (-y.re - -o.re) = -(x.re-o.re-(y.re-o.re)) by ring,abs_neg]
  rw [show -x.im - -o.im - s*(-x.re - -o.re) -
    (-y.im - -o.im - s*(-y.re - -o.re)) =
    -(x.im - o.im - s*(x.re-o.re) - (y.im-o.im-s*(y.re-o.re))) by ring,abs_neg]

theorem flip_internal (A : Finset ℂ) (o : ℂ) (s w : ℝ) :
    (internal (flip A) (-o) s w).card ≤ (internal A o s w).card := by
  apply Finset.card_le_card_of_injOn (fun e : ℂ × ℂ => (-e.1,-e.2))
  · intro e he
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp he
    obtain ⟨u,hu,hx⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv',hy⟩ := Finset.mem_image.mp hy
    rw [← hx,← hy] at hv
    simp only [← hx,← hy,neg_neg]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv'⟩,
      (flip_strip _ _ _ _ _).mp hv⟩
  · intro x _ y _ h
    simpa only [Prod.mk.injEq,neg_inj,Prod.ext_iff] using h

theorem earlier.flip_earlier (he : earlier B A) : earlier (flip A) (flip B) := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  rw [Complex.neg_re,Complex.neg_re]
  exact neg_lt_neg (he _ hv _ hu)

theorem crossing.flip_crossing (hc : crossing A B o s w) :
    crossing (flip A) (flip B) (-o) s w := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact (flip_strip _ _ _ _ _).mpr (hc _ hu _ hv)

theorem OrderedEstimate.either (ht : OrderedEstimate D q L h N)
    (hg : GeneralSample P N) (hw : W ⊆ P)
    (hs : P.card ≤ h*W.card) (ha : A ⊆ W) (hb : B ⊆ W)
    (hw' : 0 < w) (he : earlier A B ∨ earlier B A)
    (hd : (closedLabels P s w).card ≤ D*W.card) (hc : crossing A B o s w) :
    q*(A.card*B.card) < W.card^2 + q*L*((internal A o s w).card+W.card) := by
  rcases he with h₁|h₁
  · exact ht _ _ _ _ _ _ _ hg hw hs ha hb hw' h₁ hd hc
  have hs' : (flip P).card ≤ h*(flip W).card := by simpa only [flip_card] using hs
  have hd' : (closedLabels (flip P) s w).card ≤ D*(flip W).card := by
    rw [flip_card]
    exact (flip_labels P s w).trans hd
  have hu := ht _ _ _ _ _ _ _ hg.flip_sample (flip_mono hw) hs'
    (flip_mono ha) (flip_mono hb) hw' h₁.flip_earlier hd' hc.flip_crossing
  simp only [flip_card] at hu
  exact hu.trans_le (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (flip_internal A o s w) _)))

end SampleScreen

end Trace
end Directions
