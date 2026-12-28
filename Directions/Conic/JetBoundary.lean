module

public import Directions.Conic.JetBridge

/-!
# A point with only one missing direction is extreme
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem side (hp : p∈P) (hu : ∀ z∈P,z.re=p.re → z=p)
    (hm : ∀ z∈P,p.re ≤ z.re) : Vertex P p := by
  let L := changeAxes (-1) 0 0 1 0 0 (by norm_num)
  have hl (x : ℂ) : (L x).re = -x.re := by simp [L,changeAxes_re]
  rw [←vertex_iff L]
  apply vertex_lex (mem_image_of_mem _ hp)
  · intro _ hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [hl,hl]
    exact neg_le_neg (hm _ hx)
  intro _ hy he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [hl,hl,neg_inj] at he
  rw [hu _ hx he]

theorem vertical (hg : General P) (hp : p∈P) (hs : slack P=1)
    (hne : b≠a) (he : b.re=a.re)
    (hh : code (b-a)∈absent P p) : Vertex P p := by
  have hv (x y : ℂ) (hne' : y≠x) : code (y-x)=code (b-a) ↔ y.re=x.re := by
    rw [code_eq_iff_det (sub_ne_zero.mpr hne') (sub_ne_zero.mpr hne)]
    have hi : b.im≠a.im := fun h => hne (Complex.ext he h)
    simp [Directions.det,he,sub_eq_zero,hi]
  have hu (z : ℂ) (hz : z∈P) (he : z.re=p.re) : z=p := by
    by_contra! hn
    have ht : fan p z=code (b-a) := (hv p z hn).mpr he
    exact (mem_sdiff.mp hh).2 (mem_image.mpr ⟨z,mem_erase.mpr ⟨hn,hz⟩,ht⟩)
  by_cases hl : ∃ x∈P,x.re<p.re
  · by_cases hr : ∃ y∈P,p.re<y.re
    · obtain ⟨x,_,y,_,h,hn⟩ := middle hg hp hu hl hr
      have hc := (absent_card hg hp).trans hs
      have hq := card_le_one.mp hc.le _ hn _ hh
      exact (h.ne' ((hv x y (ne_of_apply_ne _ h.ne')).mp hq)).elim
    push Not at hr
    exact vertex_lex hp hr (fun z hz h => (congrArg Complex.im (hu _ hz h)).le)
  push Not at hl
  exact side hp hu hl

theorem make_vertical (hne : b≠a) : ∃ L : PlaneMap,(L b).re=(L a).re := by
  have hh : (b.im-a.im)*(b.im-a.im) - (a.re-b.re)*(b.re-a.re) ≠ 0 := by
    have : 0<(b.re-a.re)^2+(b.im-a.im)^2 := by
      by_cases h : b.re=a.re
      · have h' : b.im≠a.im := fun e => hne (Complex.ext h e)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    linarith
  refine ⟨changeAxes _ _ _ _ 0 0 hh,?_⟩
  rw [changeAxes_re,changeAxes_re]
  ring

theorem image_missing (hne : b≠a)
    (hh : code (b-a)∈absent P p) (L : PlaneMap) :
    code (L b-L a)∈absent (P.image L) (L p) := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hh
  obtain ⟨x,hx,y,hy,hd,he⟩ := mem_codes.mp h₁
  refine mem_sdiff.mpr ⟨mem_codes.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,
    L.injective.ne hd,(code_affine_iff L hd hne).mpr he⟩,?_⟩
  intro h
  obtain ⟨_,hz,hz'⟩ := mem_image.mp h
  obtain ⟨hn,hy'⟩ := mem_erase.mp hz
  obtain ⟨z,hz₀,rfl⟩ := mem_image.mp hy'
  have hi := ne_of_apply_ne L hn
  exact h₂ (mem_image.mpr ⟨z,mem_erase.mpr ⟨hi,hz₀⟩,(code_affine_iff L hi hne).mp hz'⟩)

theorem one_hole (hg : General P) (hp : p∈P) (hs : slack P=1) : Vertex P p := by
  obtain ⟨d,hd⟩ := card_pos.mp (show 0<(absent P p).card by rw [absent_card hg hp,hs];decide)
  obtain ⟨b,_,a,_,hn,rfl⟩ := mem_codes.mp (mem_sdiff.mp hd).1
  obtain ⟨L,hL⟩ := make_vertical hn
  have hl : slack (P.image L)=1 := by
    rw [slack,card_lines_affine,card_image_of_injective _ L.injective]
    exact hs
  exact (vertex_iff L).mp (vertical (hg.image_affine L) (mem_image_of_mem _ hp)
    hl (L.injective.ne hn) hL (image_missing hn hd L))

def fits (P : Finset ℂ) := ∃ L : PlaneMap, P.image L ⊆ roots (lines P).card

theorem convex_equiv (hg : General P) (hn : 2500≤P.card)
    (hm : 2*(lines P).card+3<3*P.card) :
    fits P ↔ ∀ x∈P,Vertex P x := by
  have hp := lower hg (by omega)
  constructor
  · rintro ⟨L,hL⟩
    exact (dense_polygon (by omega) (by omega) hL).2.2
  intro hv
  have he := Corners.force hg (Subset.refl P) hv rfl (by omega) (by omega)
  exact polygon_of_ellipse hg he (by omega) hm

theorem equal_case (hg : General P) (hn : 2500≤P.card) (hm : (lines P).card=P.card) :
    fits P :=
  (convex_equiv hg hn (by omega)).mpr fun _ hx => one_hole hg hx (by unfold slack;omega)

end Jet

end Directions
