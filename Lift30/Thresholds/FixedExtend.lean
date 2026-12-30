/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedTrack
/-!
# Every extremal stack extends over the same field in its original chart
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

open Turn.Petals

theorem axes_span (hr : w.re∈K) (hz : Axes K w.im z) :
    ∃ a∈K, ∃ b∈K, z = (a:ℂ)+(b:ℂ)*w := by
  obtain ⟨hm,b,hb,he⟩ := hz
  refine ⟨z.re-b*w.re,K.sub_mem hm (K.mul_mem hb hr),b,hb,?_⟩
  apply Complex.ext <;> simp [he]

theorem UnitStep.realizes (h : UnitStep K t g) (hl : Largest K t)
    (hw : IsPrimitiveRoot w t) (hg : Axes K w.im g)
    (hT : ∀ z, Axes K w.im z → PointOver K (T z)) :
    Realizes K T g t := by
  have ht := hl.six
  have h₀ : 0<t := by omega
  have ha := h.aperiodic hl
  refine ⟨chain_mono ..,?_⟩
  intro p hp
  have hc : OnEllipse (chain T g t p) := by
    refine ⟨T.symm,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [AffineEquiv.symm_apply_apply]
    exact layers_unit h₀ h.unit _ hx
  refine ⟨⟨?_,hc.general,hc,Hex.convex hc,chain_card T p h₀ h.unit ha⟩,
    chain_count T hp (by omega) h.unit ha⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hT x (axes_layers hl hw hg hx)

theorem UnitStep.realize (h : UnitStep K t g) (hl : Largest K t) :
    ∃ T, Realizes K T g t := by
  obtain ⟨w,hw,hg⟩ := h.axes
  have hn := primitive_im (by have := hl.six;omega) hw
  let T := changeAxes 1 0 0 w.im⁻¹ 0 0 (by simp [hn])
  refine ⟨T,h.realizes hl hw hg ?_⟩
  rintro z ⟨hz,a,ha,he⟩
  refine ⟨by simpa [T] using hz,?_⟩
  have hi : (T z).im = a := by
    simp only [T,changeAxes_im,zero_mul,zero_add,add_zero,he]
    field_simp
  rwa [hi]

theorem Peak.chart_points (h : Peak P K q t F)
    (hp : ∀ p∈P, PointOver K p) (hx : x∈P.image F) (hw : IsPrimitiveRoot w t) :
    PointOver K (F.symm 0) ∧ PointOver K (F.symm.linear x) ∧
      PointOver K (F.symm.linear (x*w)) := by
  have h₀ : 0<t := by have := h.largest.six;omega
  have hx' : ∀ y∈P.image F, PointOver K (F.symm y) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    simpa using hp a ha
  have hn : -x∈P.image F := by
    simpa using h.periodic (-1) ((mem_roots h₀).mpr h.largest.even.neg_one_pow) _ hx
  have hc : PointOver K (F.symm 0) := by
    have hhalf : (1/2:ℝ) ∈ K := K.div_mem K.one_mem (by norm_num)
    have hs := point_add (point_smul hhalf (hx' x hx)) (point_smul hhalf (hx' _ hn))
    rw [←affine_comb F.symm x (-x) (show (1/2:ℝ)+1/2 = 1 by norm_num),
      smul_neg,add_neg_cancel] at hs
    exact hs
  refine ⟨hc,point_linear hc (hx' _ hx),point_linear hc (hx' _ ?_)⟩
  rw [mul_comm]
  exact h.periodic _ ((mem_roots h₀).mpr hw.pow_eq_one) _ hx

theorem Peak.include_axes (h : Peak P K q t F) (hp : ∀ p∈P, PointOver K p)
    (hx : x∈P.image F) (hw : IsPrimitiveRoot w t) (hz : Axes K w.im z) :
    PointOver K (F.symm (x*z)) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := axes_span (axes_primitive h.largest.admissible hw).1 hz
  obtain ⟨hc,hu,hv⟩ := h.chart_points hp hx hw
  rw [affine_linear,map_linear_sum]
  exact point_add (point_add (point_smul ha hu) (point_smul hb hv)) hc

theorem Peak.extend (h : Peak P K q t F) (hp : ∀ p∈P, PointOver K p) :
    ∃ T g, UnitStep K t g ∧ P=Drop.chain T g t q ∧ Realizes K T g t := by
  obtain ⟨a,g,ha,hg,he⟩ := h.stack (of_coordinates hp)
  let H := multiplyBy a (unit_ne (h.unit _ ha))
  refine ⟨H.trans F.symm,g,hg,?_,?_⟩
  · have hh : P.image F = (layers g t q).image H := he
    rw [← image_affine_symm F P,hh,image_image]
    rfl
  obtain ⟨w,hw,hg'⟩ := hg.axes
  exact hg.realizes h.largest hw hg' (fun _ hz => h.include_axes hp ha hw hz)

theorem trace_degree_eq [FiniteDimensional ℚ K] (ha : Admissible K t)
    (hd : 2*Module.finrank ℚ K=t.totient) (hw : IsPrimitiveRoot w t) :
    K=realCyclo w := by
  obtain ⟨hL,hm⟩ := realCyclo_degree ha.1 hw
  exact (IntermediateField.eq_of_le_of_finrank_le (realCyclo_le ha hw) (by omega)).symm

theorem trace_le_cyclo (ht : 0<t) (hw : IsPrimitiveRoot w t) :
    realCyclo w ≤ IntermediateField.comap (IsScalarTower.toAlgHom ℚ ℝ ℂ) (cyclo w) := by
  rw [realCyclo,IntermediateField.adjoin_simple_le_iff]
  change ((2*w.re:ℝ):ℂ) ∈ cyclo w
  have he : ((2*w.re:ℝ):ℂ) = w+w⁻¹ := by
    rw [Complex.inv_eq_conj (roots_unit ht ((mem_roots ht).mpr hw.pow_eq_one)),Complex.add_conj]
  rw [he]
  exact (cyclo w).add_mem (mem_cyclo w) ((cyclo w).inv_mem (mem_cyclo w))

theorem UnitStep.parameter [FiniteDimensional ℚ K] (h : UnitStep K t g)
    (ha : Admissible K t) (hd : 2*Module.finrank ℚ K=t.totient) : Parameter t g := by
  obtain ⟨w,hw,hg⟩ := h.axes
  have ht : 0<t := by have := ha.1;omega
  have hK := trace_le_cyclo ht hw
  rw [←trace_degree_eq ha hd hw] at hK
  obtain ⟨a,ha',b,hb,he⟩ := axes_span (axes_primitive ha hw).1 hg
  refine (parameter_iff ht hw).mpr ⟨h.unit,?_,fun hn => h.outside ((mem_roots ht).mp hn)⟩
  rw [he]
  exact (cyclo w).add_mem (hK ha') ((cyclo w).mul_mem (hK hb) (mem_cyclo w))

end Directions.BandGap.Lift.Drop
