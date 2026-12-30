/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropTrace
public import Lift30.Thresholds.DropChart
public import Lift30.Thresholds.DropChain
public import Lift30.Background.Orders.LayerClassEquiv

/-!
# Realization and extension of every admissible parameter in a fixed chart
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona Turn.Petals Turn.Wheel
variable {p q t : ℕ} {w v g g' : ℂ} {K : IntermediateField ℚ ℝ}
    {F T U : PlaneMap} {P : Finset ℂ}

structure Parameter (t : ℕ) (g : ℂ) : Prop where
  unit : ‖g‖ = 1
  outside : g^t ≠ 1
  field : ∀ w : ℂ, IsPrimitiveRoot w t → g ∈ cyclo w

theorem parameter_iff (ht : 0<t) (hw : IsPrimitiveRoot w t) :
    Parameter t g ↔ ‖g‖=1 ∧ g∈cyclo w ∧ g∉roots t := by
  rw [mem_roots ht]
  constructor
  · exact fun h => ⟨h.unit,h.field w hw,h.outside⟩
  rintro ⟨hu,hm,ho⟩
  exact ⟨hu,ho,fun v hv => by rw [cyclo_eq ht hv hw];exact hm⟩

theorem Parameter.aperiodic (h : Parameter t g) (ht : 0<t) (he : Even t) : Aperiodic g := by
  have hw := Complex.isPrimitiveRoot_exp t ht.ne'
  exact fun j hj h' => h.outside (cyclo_torsion ht he hw (h.field _ hw) hj h')

theorem Parameter.stack (h : Parameter t g) (ht : 3≤t) (he : Even t) (hp : 2≤p) :
    Stack g t p := by
  have h₀ : 0<t := by omega
  exact ⟨h.unit,(h.aperiodic h₀ he).distinct h₀ _,hp,ht⟩

theorem Parameter.equiv (h : Parameter t g) (h' : Parameter t g') (ht : 3≤t)
    (he : Even t) (hp : 2≤p) (T U : PlaneMap) :
    affineClass (chain T g t p)=affineClass (chain U g' t p) ↔
      g^t=(g')^t ∨ g^t=((g')^t)⁻¹ := by
  rw [chain,chain,affineClass_image,affineClass_image]
  exact (h.stack ht he hp).equiv (h'.stack ht he hp)

theorem Parameter.mem (h : Parameter t g) (ht : 0<t) (hw : IsPrimitiveRoot w t)
    (hv : v∈layers g t p) : v∈cyclo w := by
  obtain ⟨i,_,y,hy,rfl⟩ := mem_layers.mp hv
  exact (cyclo w).mul_mem ((cyclo w).pow_mem (h.field w hw) i) (root_mem_cyclo ht hw hy)

def Realizes (K : IntermediateField ℚ ℝ) (T : PlaneMap) (g : ℂ) (t : ℕ) : Prop :=
  Monotone (chain T g t) ∧ ∀ p : ℕ, 0<p →
    FieldSample K (chain T g t p) (p*t) ∧ (lines (chain T g t p)).card=(2*p-1)*t

theorem Parameter.realizes (h : Parameter t g) (ht : 5≤t) (he : Even t)
    (hw : IsPrimitiveRoot w t) (hF : ∀ z∈cyclo w, PointOver K (T z)) :
    Realizes K T g t := by
  have h₀ : 0<t := by omega
  have ha := h.aperiodic h₀ he
  refine ⟨chain_mono ..,?_⟩
  intro p hp
  have hc : OnEllipse (chain T g t p) := by
    refine ⟨T.symm,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [AffineEquiv.symm_apply_apply]
    exact layers_unit h₀ h.unit _ hx
  refine ⟨⟨?_,hc.general,hc,Hex.convex hc,chain_card T p h₀ h.unit ha⟩,
    chain_count T hp ht h.unit ha⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hF x (h.mem h₀ hw hx)

theorem Parameter.realize (h : Parameter t g) (ht : 5≤t) (he : Even t)
    (ha : Admissible K t) : ∃ T, Realizes K T g t := by
  obtain ⟨_,w,hw,hr⟩ := ha
  obtain ⟨T,hT⟩ := chart_of_root (by omega) hw hr
  exact ⟨T,h.realizes ht he hw hT⟩

theorem Parameter.canonical (h : Parameter t g) (ht : 5≤t) (he : Even t)
    (hw : IsPrimitiveRoot w t) : ∃ T, Realizes (realCyclo w) T g t :=
  h.realize ht he ⟨by omega,w,hw,trace_mem (by omega) hw⟩

/-- The actual points are retained at stage q. The same field chart
also realizes all later stages, with no optimality assumption on them. -/
theorem Full.extend [FiniteDimensional ℚ K] (h : Full P K q t F)
    (hp : ∀ x∈P, PointOver K x) (hq : 2≤q) :
    ∃ (T : PlaneMap) (g : ℂ), Parameter t g ∧ P = Drop.chain T g t q ∧
      Realizes K T g t ∧ ∀ w : ℂ, IsPrimitiveRoot w t → K=realCyclo w := by
  have hs := of_coordinates hp
  obtain ⟨a,g,ho,hf,he,hg⟩ := h.stack hs hq
  have ht := h.large
  let H := multiplyBy a (unit_ne hf.anchor)
  have hu : Parameter t g := ⟨hf.step,hf.infinite t (by omega),hg⟩
  refine ⟨H.trans F.symm,g,hu,?_,?_,fun _ hw => h.trace_field hs ho.start hw⟩
  · have hh : P.image F = (layers g t q).image H := he
    rw [← image_affine_symm F P,hh,image_image]
    rfl
  obtain ⟨_,w,hw,_⟩ := h.admissible
  exact hu.realizes (by omega) h.even hw (fun _ hz => h.include_cyclo hp ho.start hw hz)

end Directions.BandGap.Lift.Drop
