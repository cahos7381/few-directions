/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramFive
/-!
# One quadratic coordinate field and the least real field of directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


theorem norm_square (hw : ‖w‖=1) : w.re^2+w.im^2=1 := by
  rw [pow_two,pow_two,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hw,one_pow]

theorem im_square (hw : ‖w‖=1) (hr : w.re∈K) : w.im^2∈K := by
  rw [show w.im^2=1-w.re*w.re by have := norm_square hw;nlinarith]
  exact K.sub_mem K.one_mem (K.mul_mem hr hr)

theorem axes_of_real (hw : ‖w‖=1) (hi : w.im≠0) (hr : w.re∈K) (hx : x.re∈K)
    (he : (x/w).re∈K) : Axes K w.im x := by
  refine ⟨hx,_,K.div_mem (K.sub_mem he (K.mul_mem hx hr)) (im_square hw hr),?_⟩
  rw [Complex.div_re,Complex.normSq_eq_norm_sq,hw,one_pow,div_one,div_one]
  field_simp
  ring

theorem axes_div (hu : u^2∈K) (hx : Axes K u x) (hy : Axes K u y) (hn : ‖y‖=1) :
    Axes K u (x/y) := by
  rw [div_eq_mul_inv,Complex.inv_eq_conj hn]
  obtain ⟨hr,t,ht,he⟩ := hy
  exact Axes.mul hu hx ⟨by simpa using hr,-t,K.neg_mem ht,by simp [he]⟩

theorem im_nonzero (hw : ‖w‖=1) (h₁ : w≠1) (h₂ : w≠-1) : w.im≠0 := by
  intro hi
  have he := norm_square hw
  have hz : (w.re-1)*(w.re+1)=0 := by rw [hi] at he;nlinarith
  rcases mul_eq_zero.mp hz with h|h
  · exact h₁ (Complex.ext (sub_eq_zero.mp h) hi)
  exact h₂ (Complex.ext (by simp [eq_neg_of_add_eq_zero_left h]) (by simp [hi]))

/-- All angular differences can be written using the same quadratic coordinate. -/
structure System (K : IntermediateField ℚ ℝ) (u : ℝ) (P : Finset ℂ) : Prop where
  nonzero : u≠0
  square : u^2∈K
  ratio : ∀ x∈P, ∀ y∈P, Axes K u (x/y)

theorem RealParts.system (h : RealParts K P) (hu : UnitSet P) (hn : 3≤P.card) :
    ∃ u, System K u P := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<P.card by omega)
  have hc : ¬P⊆{a,-a} := by
    intro hs
    have := (card_le_card hs).trans (card_insert_le a {-a})
    rw [card_singleton] at this
    omega
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hb'
  have ha' := unit_ne (hu _ ha)
  have hw : ‖b/a‖=1 := by rw [norm_div,hu _ hb,hu _ ha,div_one]
  have hi := im_nonzero hw (mt (div_eq_one_iff_eq ha').mp hb'.1)
    (fun he => hb'.2 (by rw [(div_eq_iff ha').mp he,neg_one_mul]))
  have hr := h _ hb _ ha
  have hs := im_square hw hr
  have hf : ∀ x∈P, Axes K (b/a).im (x/a) := by
    intro x hx
    exact axes_of_real hw hi hr (h _ hx _ ha)
      (by rw [div_div_div_cancel_right₀ ha'];exact h _ hx _ hb)
  refine ⟨_,hi,hs,?_⟩
  intro x hx y hy
  rw [←div_div_div_cancel_right₀ ha' x y]
  exact axes_div hs (hf _ hx) (hf _ hy) (by rw [norm_div,hu _ hy,hu _ ha,div_one])

theorem axes_frame (ha : a≠0) (hu : u≠0) (h : ∀ x∈P, Axes K u (x/a)) : Over K P := by
  let F := multiplyBy a⁻¹ (inv_ne_zero ha)
  let G := changeAxes 1 0 0 u⁻¹ 0 0 (by simp [hu])
  have he : ∀ x∈P.image (F.trans G), PointOver K x := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,b,hb,hb'⟩ := h _ hz
    have hf : F z=z/a := by simp [F,multiplyBy_apply,div_eq_mul_inv,mul_comm]
    rw [AffineEquiv.trans_apply,hf]
    refine ⟨by simpa [G] using hr,?_⟩
    have hi : (G (z/a)).im=b := by
      simp only [G,changeAxes_im,zero_mul,zero_add,add_zero,hb']
      field_simp
    rwa [hi]
  have hs := over_image (of_coordinates he) (F.trans G).symm
  rwa [image_affine_symm] at hs

theorem RealParts.over (h : RealParts K P) (hu : UnitSet P) (hn : 3≤P.card) : Over K P := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨u,hs⟩ := h.system hu hn
  exact axes_frame (unit_ne (hu _ ha)) hs.nonzero (fun _ hx => hs.ratio _ hx _ ha)

theorem over_iff (hu : UnitSet P) (hn : 5≤P.card) : Over K P ↔ RealParts K P :=
  ⟨fun hp => real_parts hu hp hn,fun h => h.over hu (by omega)⟩

/-- The least field of definition after arbitrary affine changes of frame. -/
def field (P : Finset ℂ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {r | ∃ x∈P, ∃ y∈P, (x/y).re=r}

theorem field_iff (hu : UnitSet P) (hn : 5≤P.card) : Over K P ↔ field P≤K := by
  rw [over_iff hu hn,field,IntermediateField.adjoin_le_iff]
  constructor
  · rintro h _ ⟨x,hx,y,hy,rfl⟩
    exact h _ hx _ hy
  exact fun h _ hx _ hy => h ⟨_,hx,_,hy,rfl⟩

end Directions.BandGap.Lift.Drop.Gram
