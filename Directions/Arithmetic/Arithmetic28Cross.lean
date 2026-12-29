module

public import Directions.Arithmetic.Corona28Rigid
public import Directions.Coordinates.Mantle27LiteralSlopes
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Cross ratios of directions in a real subfield

The two affine frames below need not be defined over the same field.
Four successive directions of a regular orbit suffice. No assumption on
the locations of the points, or on the other directions, is needed for
the projective calculation.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Classical

namespace Directions.Arithmetic

variable {P Q : Finset ℂ} {F G : PlaneMap} {a b c d w z : ℂ} {K : IntermediateField ℚ ℝ}

/-- All finite slopes in one affine frame belong to K. Vertical chords are allowed. -/
def Over (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  ∃ G : PlaneMap, ∀ s : ℝ, some s ∈ Literal.slopes (P.image G) → s ∈ K

/-- Both real coordinates belong to K. -/
def PointOver (K : IntermediateField ℚ ℝ) (z : ℂ) : Prop := z.re ∈ K ∧ z.im ∈ K

theorem of_coordinates (h : ∀ p ∈ P, PointOver K p) : Over K P := by
  refine ⟨AffineEquiv.refl ℝ ℂ,?_⟩
  change ∀ s : ℝ, some s ∈ Literal.slopes (P.image id) → s ∈ K
  rw [image_id]
  intro s hs
  obtain ⟨p,hp,q,hq,_,e⟩ := Literal.mem_slopes.mp hs
  unfold Literal.slope at e
  split at e
  · contradiction
  rw [← Option.some.inj e]
  exact K.div_mem (K.sub_mem (h q hq).2 (h p hp).2) (K.sub_mem (h q hq).1 (h p hp).1)

theorem Over.mono (h : Over K P) (hs : Q ⊆ P) : Over K Q := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F,fun s ht => hF s ?_⟩
  obtain ⟨p,hp,q,hq,e,r⟩ := Literal.mem_slopes.mp ht
  exact Literal.mem_slopes.mpr ⟨p,image_mono F hs hp,q,image_mono F hs hq,e,r⟩

theorem PointOver.det_mem (ha : PointOver K a) (hb : PointOver K b) : det a b ∈ K :=
  K.sub_mem (K.mul_mem ha.1 hb.2) (K.mul_mem ha.2 hb.1)

theorem representative (h : ∀ s : ℝ, some s ∈ Literal.slopes P → s ∈ K)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    ∃ x : ℂ, PointOver K x ∧ x ≠ 0 ∧ code x = code (a-b) := by
  have hab := sub_ne_zero.mpr hne
  by_cases he : a.re=b.re
  · refine ⟨I,⟨by simp,by simp⟩,I_ne_zero,?_⟩
    rw [code_eq_iff_det I_ne_zero hab]
    simp [det,he]
  let s := (a.im-b.im)/(a.re-b.re)
  have hs : s∈K := h s (Literal.mem_slopes.mpr ⟨b,hb,a,ha,hne.symm,by simp [Literal.slope,s,he]⟩)
  refine ⟨axis s,⟨by simp,by simpa using hs⟩,axis_ne s,?_⟩
  rw [code_eq_iff_det (axis_ne s) hab]
  simp only [det,axis_re,axis_im,sub_re,sub_im,one_mul,s,div_mul_cancel₀ _ (sub_ne_zero.mpr he),
    sub_self]

/-- Homogeneous representatives in K for all the directions in an arbitrary second frame. -/
theorem Over.representatives (h : Over K P) (F : PlaneMap) :
    ∃ L : PlaneMap, ∀ z∈codes (P.image F),
      ∃ x : ℂ, PointOver K x ∧ L.linear x ≠ 0 ∧ code (L.linear x) = z := by
  obtain ⟨G,hG⟩ := h
  let L := G.symm.trans F
  refine ⟨L,?_⟩
  have hr : (P.image G).image L = P.image F := by
    rw [image_image]
    exact image_congr fun p _ => by simp [L]
  rw [←hr,codes_affine]
  intro z hz
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hz
  obtain ⟨hp,hq,he⟩ := mem_offDiag.mp hpq
  obtain ⟨x,hx,hn,heq⟩ := representative hG hp hq he
  have hl : L.linear x ≠ 0 := by simpa using hn
  refine ⟨x,hx,hl,?_⟩
  change code (L.linear x) = code (L p-L q)
  rw [affine_sub,code_eq_iff hl (by rw [map_sub]; exact sub_ne_zero.mpr (L.linear.injective.ne he))]
  obtain ⟨r,hr⟩ := (code_eq_iff hn (sub_ne_zero.mpr he)).mp heq
  exact ⟨r,by rw [←map_smul,hr]⟩

def area (F : PlaneMap) : ℂ :=
  F.linear 1 * conj (F.linear I) - F.linear I * conj (F.linear 1)

theorem difference (F : PlaneMap) (ha : F.linear a ≠ 0) (hb : F.linear b ≠ 0) :
    (code (F.linear a)-code (F.linear b)) * conj (F.linear a) * conj (F.linear b) =
      area F * ↑(det a b) := by
  have hc : ∀ x : ℂ, F.linear x = ↑x.re*F.linear 1 + ↑x.im*F.linear I := by
    intro x
    rw [←real_smul,←real_smul,←map_smul,←map_smul,←map_add]
    congr 1
    apply Complex.ext <;> simp
  have hn : conj (F.linear a) ≠ 0 := by simpa using ha
  have hm : conj (F.linear b) ≠ 0 := by simpa using hb
  calc
    _ = F.linear a * conj (F.linear b) - F.linear b * conj (F.linear a) := by
      unfold code
      field_simp
    _ = _ := by
      rw [hc a,hc b]
      simp only [area,det,map_add,map_mul,conj_ofReal,ofReal_sub,ofReal_mul]
      ring

/-- Cross ratio convention chosen to give 2 + w + w⁻¹ on a geometric progression. -/
def ratio (a b c d : ℂ) : ℂ := (c-a)*(d-b) / ((b-a)*(d-c))

theorem ratio_formula (F : PlaneMap) (ha : F.linear a ≠ 0) (hb : F.linear b ≠ 0)
    (hc : F.linear c ≠ 0) (hd : F.linear d ≠ 0) :
    ratio (code (F.linear a)) (code (F.linear b)) (code (F.linear c)) (code (F.linear d)) =
      ↑(det c a * det d b / (det b a * det d c) : ℝ) := by
  let r := fun z => conj (F.linear z)
  let k := fun z => code (F.linear z)
  have hr : r a*r b*r c*r d ≠ 0 := by simp [r,ha,hb,hc,hd]
  have e : ((k c-k a)*(k d-k b)) * (r a*r b*r c*r d) =
      area F ^ 2 * (↑(det c a) * ↑(det d b)) := by
    rw [show area F ^ 2 * (↑(det c a) * ↑(det d b)) =
      area F * ↑(det c a) * (area F * ↑(det d b)) by ring,
      ←difference F hc ha, ←difference F hd hb]
    unfold r k
    ring
  have f : ((k b-k a)*(k d-k c)) * (r a*r b*r c*r d) =
      area F ^ 2 * (↑(det b a) * ↑(det d c)) := by
    rw [show area F ^ 2 * (↑(det b a) * ↑(det d c)) =
      area F * ↑(det b a) * (area F * ↑(det d c)) by ring,
      ←difference F hb ha, ←difference F hd hc]
    unfold r k
    ring
  have hs : area F ≠ 0 := by
    have h1 : F.linear 1 ≠ 0 := by simp
    have hi : F.linear I ≠ 0 := by simp
    have he : code (F.linear 1) ≠ code (F.linear I) := by
      rw [ne_eq,code_eq_iff h1 hi]
      rintro ⟨t,ht⟩
      rw [←map_smul,F.linear.injective.eq_iff] at ht
      simpa using congrArg Complex.re ht
    have hx := difference F h1 hi
    simp only [det,one_re,I_im,one_im,I_re,zero_mul,sub_zero,ofReal_one,mul_one] at hx
    rw [←hx]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr he) (by simp)) (by simp)
  unfold ratio
  rw [←mul_div_mul_right _ _ hr,e,f,mul_div_mul_left _ _ (pow_ne_zero 2 hs)]
  simp only [ofReal_div,ofReal_mul]

theorem Over.cross (h : Over K P) (F : PlaneMap)
    (ha : a∈codes (P.image F)) (hb : b∈codes (P.image F))
    (hc : c∈codes (P.image F)) (hd : d∈codes (P.image F)) :
    ∃ t ∈ K, (t:ℂ) = ratio a b c d := by
  obtain ⟨L,hL⟩ := h.representatives F
  obtain ⟨x,hx,h1,rfl⟩ := hL a ha
  obtain ⟨y,hy,h2,rfl⟩ := hL b hb
  obtain ⟨u,hu,h3,rfl⟩ := hL c hc
  obtain ⟨v,hv,h4,rfl⟩ := hL d hd
  exact ⟨_,K.div_mem (K.mul_mem (hu.det_mem hx) (hv.det_mem hy))
    (K.mul_mem (hy.det_mem hx) (hv.det_mem hu)),(ratio_formula L h1 h2 h3 h4).symm⟩

theorem ratio_progression (hz : z≠0) (hw : w≠0) (hn : w≠1) :
    ratio z (w*z) (w^2*z) (w^3*z) = 2 + (w + w⁻¹) := by
  rw [ratio, show w*z-z = (w-1)*z by ring,show w^3*z-w^2*z = w^2*(w-1)*z by ring]
  have h := sub_ne_zero.mpr hn
  field_simp
  ring

theorem Over.trace (h : Over K P) (F : PlaneMap) (hw : w≠0) (hn : w≠1)
    (ha : z∈codes (P.image F)) (hb : w*z∈codes (P.image F))
    (hc : w^2*z∈codes (P.image F)) (hd : w^3*z∈codes (P.image F)) :
    ∃ t ∈ K, (t:ℂ) = w + w⁻¹ := by
  obtain ⟨t,ht,he⟩ := h.cross F ha hb hc hd
  rw [ratio_progression (unit_ne (Corona.codes_unit ha)) hw hn] at he
  refine ⟨t-2,K.sub_mem ht (by norm_num),?_⟩
  push_cast
  rw [he]
  ring

end Directions.Arithmetic
