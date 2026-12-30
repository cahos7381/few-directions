/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearTrack
public import Lift30.Fields.NearOrbit
/-!
# Coordinates and trace fields of large-period fragments
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

open Turn.Petals Turn.Wheel

theorem over_image (hp : Over K P) (F : PlaneMap) : Over K (P.image F) := by
  obtain ⟨G,hG⟩ := hp
  refine ⟨F.symm.trans G,?_⟩
  have h : (P.image F).image (F.symm.trans G)=P.image G := by
    rw [image_image]
    apply image_congr
    intro x _
    exact congrArg G (F.symm_apply_apply x)
  rw [h]
  exact hG

theorem step_over (h : UnitStep K t g) (ha : Admissible K t)
    (T : PlaneMap) (q : ℕ) : Over K (chain T g t q) := by
  apply over_image
  obtain ⟨w,hw,hg⟩ := h.axes
  have hn := primitive_im (by have := ha.1;omega) hw
  let U := changeAxes 1 0 0 w.im⁻¹ 0 0 (by simp [hn])
  have he : ∀ x∈(layers g t q).image U, PointOver K x := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,y,hy,rfl⟩ := mem_layers.mp hz
    have hu := (axes_primitive ha hw).2.1
    obtain ⟨hr,b,hb,he⟩ := Axes.mul hu (Axes.pow hu hg i) (roots_axes ha hw hy)
    refine ⟨by simpa [U] using hr,?_⟩
    have hi : (U (g^i*y)).im=b := by
      simp only [U,changeAxes_im,zero_mul,zero_add,add_zero,he]
      field_simp
    rwa [hi]
  have hf := over_image (of_coordinates he) U.symm
  rwa [image_affine_symm] at hf

theorem MaxOrder.extend (hl : MaxOrder K t) (h : UnitStep K t g)
    (ht : 5≤t) (hq : 0<q) (hp : ∀ z∈chain T g t q, PointOver K z) :
    Realizes K T g t := by
  have ht' : 0<t := by omega
  have ha := hl.aperiodic h
  obtain ⟨w,hw,hg⟩ := h.axes
  have hr : ∀ z∈roots t, PointOver K (T z) :=
    fun z hz => hp _ (mem_image_of_mem _ (layers_roots hq hz))
  have h₁ := hr _ (one_mem_roots ht')
  have hc : PointOver K (T 0) := by
    have hhalf : (1/2:ℝ) ∈ K := K.div_mem K.one_mem (by norm_num)
    have h₂ := hr _ ((mem_roots ht').mpr hl.even.neg_one_pow)
    have hs := point_add (point_smul hhalf h₁) (point_smul hhalf h₂)
    rw [←affine_comb T 1 (-1) (show (1/2:ℝ)+1/2 = 1 by norm_num),
      smul_neg,add_neg_cancel] at hs
    exact hs
  have hh := hr w ((mem_roots ht').mpr hw.pow_eq_one)
  refine ⟨chain_mono ..,?_⟩
  intro j hj
  have hu : OnEllipse (chain T g t j) := by
    refine ⟨T.symm,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [AffineEquiv.symm_apply_apply]
    exact layers_unit ht' h.unit _ hx
  refine ⟨⟨?_,hu.general,hu,Hex.convex hu,chain_card T _ ht' h.unit ha⟩,
    chain_count T hj ht h.unit ha⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨i,_,y,hy,rfl⟩ := mem_layers.mp hx
  obtain ⟨h₃,h₄,-⟩ := axes_primitive hl.admissible hw
  obtain ⟨a,ha,b,hb,he⟩ := axes_span h₃
    (Axes.mul h₄ (Axes.pow h₄ hg i) (roots_axes hl.admissible hw hy))
  rw [he,affine_linear,←one_mul ((a:ℂ)+(b:ℂ)*w),map_linear_sum,one_mul]
  exact point_add (point_add (point_smul ha (point_linear hc h₁))
    (point_smul hb (point_linear hc hh))) hc

theorem large_period_degree [FiniteDimensional ℚ K] (hk : Module.finrank ℚ K≤d)
    (ha : Admissible K r) (ht : cap d<2*r) :
    2*Module.finrank ℚ K=r.totient := by
  have hm : MaxOrder K r := OrderBound.maximal (K:=K) (t:=cap d)
    (fun _ hu => (admissible_eligible hk hu).le_cap) ha ht
  have hlo : d<r.totient := by
    by_contra! he
    have hh : Eligible d (2*r) := ⟨by have := ha.1;omega,by
      rw [Nat.totient_mul_of_dvd (even_iff_two_dvd.mp hm.even)]
      omega⟩
    exact ht.not_ge hh.le_cap
  obtain ⟨hr,w,hw,hv⟩ := ha
  have := Module.finrank_pos (R:=ℚ) (M:=K)
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) (degree_dvd K (by omega) hw hv) (by omega)

end Directions.BandGap.Lift.Drop

