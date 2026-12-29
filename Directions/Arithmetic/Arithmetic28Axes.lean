module

public import Directions.Arithmetic.Arithmetic28Minimum
public import Directions.Arithmetic.CoronaExtend

/-!
# Realizing the permissible periods over a specified real field

A real subfield K supports all the powers of w on a K-ellipse exactly
when it contains the trace of w. The same chart admits arbitrarily many
distinct rotations of this regular layer with no short relations.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise ComplexConjugate

namespace Directions.Arithmetic

open Phase Turn.Shapes Turn.Petals Corona
variable {K : IntermediateField ℚ ℝ} {u : ℝ} {w x y g : ℂ} {h k n : ℕ}
  {P D S : Finset ℂ}

/-- Only periods at least four can improve the default bound. -/
def Admissible (K : IntermediateField ℚ ℝ) (h : ℕ) : Prop :=
  4 ≤ h ∧ ∃ w : ℂ, IsPrimitiveRoot w h ∧ ∃ t ∈ K, (t:ℂ)=w+w⁻¹

theorem Admissible.bound [FiniteDimensional ℚ K] (hw : Admissible K h) :
    h ≤ capacity (Module.finrank ℚ K) := by
  obtain ⟨hh,w,hw,ht⟩ := hw
  exact le_capacity Module.finrank_pos (degree_dvd K (by omega) hw ht)

theorem Over.admissible (hp : Over K P) (F : PlaneMap) (hh : 4≤h)
    (hu : Periodic D h) (hs : codes (P.image F) ⊆ D)
    (hd : 3*D.card < 4*(lines P).card) : Admissible K h := by
  have hw := isPrimitiveRoot_exp h (by omega)
  obtain ⟨_,ha,hb,hc,hd'⟩ := four_in_support (by omega) hw hu hs
    (by rw [card_codes_affine,←card_lines];exact hd)
  exact ⟨hh,_,hw,hp.trace F (hw.ne_zero (by omega)) (hw.ne_one (by omega)) ha hb hc hd'⟩

/-- In the real basis (1, iu) both coordinates lie in K. -/
def Axes (K : IntermediateField ℚ ℝ) (u : ℝ) (z : ℂ) : Prop :=
  z.re∈K ∧ ∃ y∈K, z.im = y*u

theorem Axes.mul (hu : u^2∈K) (hx : Axes K u x) (hy : Axes K u y) : Axes K u (x*y) := by
  obtain ⟨hx,a,ha,he⟩ := hx
  obtain ⟨hy,b,hb,hf⟩ := hy
  constructor
  · rw [mul_re,he,hf,show (a*u)*(b*u)=(a*b)*u^2 by ring]
    exact K.sub_mem (K.mul_mem hx hy) (K.mul_mem (K.mul_mem ha hb) hu)
  exact ⟨x.re*b+a*y.re,K.add_mem (K.mul_mem hx hb) (K.mul_mem ha hy),
    by rw [mul_im,he,hf];ring⟩

theorem Axes.pow (hu : u^2∈K) (hx : Axes K u x) (n : ℕ) : Axes K u (x^n) := by
  induction n with
  | zero => exact ⟨by simp,0,by simp,by simp⟩
  | succ n ih => rw [pow_succ];exact Axes.mul hu ih hx

theorem axis_wrap (hu : u^2∈K) (n : ℕ) : Axes K u (wrap (n*u)) := by
  have hn : (n:ℝ)∈K := K.natCast_mem _
  have ht : ((n:ℝ)*u)*((n:ℝ)*u)∈K := by
    rw [show ((n:ℝ)*u)*((n:ℝ)*u)=(n*n:ℝ)*u^2 by ring]
    exact K.mul_mem (K.mul_mem hn hn) hu
  let r := 1+((n:ℝ)*u)*((n:ℝ)*u)
  have hr : r∈K := K.add_mem (K.one_mem) ht
  constructor
  · have he : (wrap (n*u)).re = 1/r - ((n:ℝ)*u)*((n:ℝ)*u)/r := by
      simp only [wrap,code,div_re,normSq_apply,conj_re,conj_im,axis_re,axis_im,r]
      ring
    rw [he]
    exact K.sub_mem (K.div_mem K.one_mem hr) (K.div_mem ht hr)
  refine ⟨(n+n:ℝ)/r,K.div_mem (K.add_mem hn hn) hr,?_⟩
  simp only [wrap,code,div_im,normSq_apply,conj_re,conj_im,axis_re,axis_im,r]
  ring

theorem Admissible.axes (hw : Admissible K h) :
    ∃ u : ℝ, u ≠ 0 ∧ u^2∈K ∧ ∀ x∈roots h, Axes K u x := by
  obtain ⟨hh,w,hw,t,ht,he⟩ := hw
  have hh' : 0<h := by omega
  have hn := roots_unit hh' ((mem_roots hh').mpr hw.pow_eq_one)
  rw [Complex.inv_eq_conj hn,Complex.add_conj,Complex.ofReal_inj] at he
  have hr : w.re ∈ K := by
    have hm := K.div_mem ht (show (2:ℝ)∈K by norm_num)
    rwa [he,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at hm
  have hi : w.im≠0 := by
    intro hi
    have hw' : conj w = w := Complex.ext (by simp) (by simp [hi])
    exact hw.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ)≠0) (by omega)
      (by simpa only [sq,hw'] using unit_conj hn)
  have hu : w.im^2∈K := by
    have hle := normSq_eq_norm_sq w
    rw [hn,one_pow,normSq_apply] at hle
    rw [show w.im^2=1-w.re*w.re by nlinarith]
    exact K.sub_mem K.one_mem (K.mul_mem hr hr)
  refine ⟨w.im,hi,hu,?_⟩
  intro x hx
  let _ : NeZero h := ⟨hh'.ne'⟩
  obtain ⟨i,_,rfl⟩ := hw.eq_pow_of_pow_eq_one ((mem_roots hh').mp hx)
  exact Axes.pow hu ⟨hr,1,K.one_mem,by simp⟩ i

theorem many_steps (hu : u^2∈K) (hne : u≠0) (hh : 0<h) (n : ℕ) :
    ∃ g : ℂ, ‖g‖=1 ∧ Axes K u g ∧ Distinct (g^h) n := by
  let E := (range n).biUnion (fun j => roots (h*j))
  let f := fun t : ℕ => wrap (t*u)
  have hinj : Function.Injective f := by
    intro a b he
    exact_mod_cast mul_right_cancel₀ hne (wrap_injective he)
  have hex : ∃ t, f t ∉ E := by
    by_contra! he
    have hs : (range (E.card+1)).image f ⊆ E := image_subset_iff.mpr (fun t _ => he t)
    have ht := card_le_card hs
    rw [card_image_of_injective _ hinj,card_range] at ht
    omega
  obtain ⟨t,ht⟩ := hex
  refine ⟨f t,wrap_norm _,axis_wrap hu t,?_⟩
  intro j hj hj' he
  exact ht (mem_biUnion.mpr ⟨j,mem_range.mpr hj',
    (mem_roots (Nat.mul_pos hh hj)).mpr (by rw [pow_mul,he])⟩)

theorem Admissible.realize (hw : Admissible K h) (k : ℕ) :
    ∃ (g : ℂ) (F : PlaneMap), ‖g‖=1 ∧ Distinct (g^h) (2*k-1) ∧
      ∀ S ⊆ layers g h k, OnEllipse (S.image F) ∧ ∀ x ∈ S.image F, PointOver K x := by
  have hh : 0<h := by have := hw.1;omega
  obtain ⟨u,hn,hu,hx⟩ := hw.axes
  obtain ⟨g,hg,hg',hd⟩ := many_steps hu hn hh (2*k-1)
  let F := changeAxes 1 0 0 u⁻¹ 0 0 (by simp [hn])
  refine ⟨g,F,hg,hd,?_⟩
  intro S hs
  constructor
  · refine ⟨F.symm,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [AffineEquiv.symm_apply_apply]
    exact layers_unit hh hg _ (hs hx)
  intro z hz
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
  have ha : Axes K u x := by
    obtain ⟨j,_,y,hy,rfl⟩ := mem_layers.mp (hs hx')
    exact Axes.mul hu (Axes.pow hu hg' j) (hx _ hy)
  obtain ⟨hr,a,ha,he⟩ := ha
  refine ⟨by simpa [F] using hr,?_⟩
  have hi : (F x).im = a := by
    simp only [F,changeAxes_im,zero_mul,zero_add,add_zero,he]
    field_simp
  rwa [hi]

end Directions.Arithmetic
