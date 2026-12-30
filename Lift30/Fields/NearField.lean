/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearUnique
/-!
# The smallest supporting subfield for an individual stack or fragment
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

open Turn Turn.Petals Turn.Wheel Turn.Neck Turn.Shapes
open scoped ComplexConjugate

variable {i : ℕ}

variable {L : IntermediateField ℚ ℝ}

def directionField (q : ℕ) (w g : ℂ) : IntermediateField ℚ ℝ :=
  if q=1 then realCyclo w else IntermediateField.adjoin ℚ {2*w.re,g.re,(w*g).re}

theorem directionField_le (ht : 4≤t) (hw : IsPrimitiveRoot w t) :
    directionField q w g ≤ L ↔
      Admissible L t ∧ (q≠1 → g.re∈L ∧ (w*g).re∈L) := by
  have hr : 2*w.re∈L ↔ Admissible L t := by
    constructor
    · intro h
      have hu : 0<t := by omega
      obtain ⟨a,ha,he⟩ := trace_mem hu hw
      exact ⟨ht,w,hw,a,(IntermediateField.adjoin_simple_le_iff.mpr h) ha,he⟩
    intro h
    exact IntermediateField.adjoin_simple_le_iff.mp (realCyclo_le h hw)
  by_cases hq : q=1
  · rw [directionField,ite_eq_left hq,realCyclo,IntermediateField.adjoin_simple_le_iff,hr]
    simp [hq]
  rw [directionField,ite_eq_right hq,IntermediateField.adjoin_le_iff,←hr]
  simp [Set.insert_subset_iff,hq]

theorem over_larger (hp : Over K P) (h : K≤L) : Over L P := by
  obtain ⟨F,hF⟩ := hp
  exact ⟨F,fun _ hx => h (hF _ hx)⟩

theorem over_order (hp : Over L (chain T g r q)) (hq : 0<q) (hr : 4≤r) :
    Admissible L r := by
  have hr' : 0<r := by omega
  have ho := OneLayer.of_dense hr' (Subset.refl (roots r)) (by rw [card_roots hr'];omega)
  apply orbit_admissible hp T.symm (z:=-1) hr
  intro a ha
  rw [chain,image_affine_symm]
  apply codes_mono (layers_roots hq)
  rw [ho.dirs]
  exact mem_image.mpr ⟨a,ha,mul_comm ..⟩

theorem over_step (h : Stack g t q) (ht : 4≤t) (hp : Over L (chain T g t q))
    (hw : IsPrimitiveRoot w t) : g.re∈L ∧ (w*g).re∈L := by
  have hq := h.width
  have ha := over_order hp (by omega) ht
  have hz := (mem_roots h.pos).mpr hw.pow_eq_one
  have hu := roots_unit h.pos hz
  have hr := (axes_primitive ha hw).1
  have hl {x : ℂ} (hx : x∈layers g t (2*q-1)) :
      x*(-1)∈codes ((chain T g t q).image T.symm) := by
    rw [chain,image_affine_symm,mul_neg_one]
    rw [←h.labels] at hx
    obtain ⟨a,ha,he⟩ := mem_image.mp hx
    rw [←he,neg_neg]
    exact ha
  have hi (a : ℂ) (hh : a∈roots t) : a*g∈layers g t (2*q-1) :=
    mem_layers.mpr ⟨1,by omega,a,hh,by rw [pow_one,mul_comm]⟩
  have h₀ := hl (layers_roots (by omega : 0<2*q-1) (one_mem_roots h.pos))
  rw [one_mul] at h₀
  have h₁ := hl (layers_roots (by omega : 0<2*q-1) hz)
  have h₂ := hl (hi 1 (one_mem_roots h.pos))
  rw [one_mul] at h₂
  have h₃ := hl (hi w hz)
  have h₄ := hl (hi _ (mul_mem_roots h.pos hz hz))
  rw [mul_assoc w] at h₃
  rw [mul_assoc w w, mul_assoc w (w*g)] at h₄
  have hn := hw.ne_one (by omega)
  refine ⟨real_square hp T.symm hu hn hr h.unit h₀ h₁ h₂ h₃,?_⟩
  rw [←mul_assoc] at h₃
  exact real_square hp T.symm hu hn hr (by rw [norm_mul,hu,h.unit,one_mul]) h₀ h₁ h₃ h₄

theorem step_exists (ha : Admissible K r) : ∃ g, UnitStep K r g := by
  have ht := ha.1
  obtain ⟨_,w,hw,_⟩ := (show Admissible K r from ha)
  obtain ⟨g,hg,hg',hd⟩ := many_steps (axes_primitive ha hw).2.1 (primitive_im (by omega) hw)
    (by omega : 0<r) 2
  exact ⟨g,hg,fun e => hd 1 (by decide) (by decide) (by rw [pow_one,e]),w,hw,hg'⟩

theorem one_stack (g : ℂ) (r : ℕ) : layers g r 1=roots r := by
  refine Subset.antisymm ?_ (layers_roots (by decide))
  intro x hx
  obtain ⟨i,hi,y,hy,rfl⟩ := mem_layers.mp hx
  simpa only [show i=0 by omega,pow_zero,one_mul] using hy

theorem Fragment.support (h : Fragment P K s q r T g) (hb : OrderBound K t)
    (ht : t<2*s) (hs : 5≤s) (hw : IsPrimitiveRoot w r) (L : IntermediateField ℚ ℝ) :
    Over L P ↔ directionField q w g≤L := by
  have hr := h.admissible.1
  have hq := h.width
  rw [directionField_le hr hw]
  constructor
  · intro hp
    have hp' := same_field hp h.sub (by rw [h.same hb ht hs])
    exact ⟨over_order hp' hq hr,fun hn =>
      over_step ((h.maximal hb ht).stack h.step (by omega)) hr hp' hw⟩
  rintro ⟨ha,hg⟩
  by_cases he : q=1
  · subst q
    obtain ⟨z,hz⟩ := step_exists ha
    have hc := step_over hz ha T 1
    rw [chain,one_stack] at hc
    apply hc.mono
    simpa only [chain,one_stack] using h.sub
  have hz : UnitStep L r g := ⟨h.step.unit,h.step.outside,w,hw,
    axes_of_mul_re ha hw (hg he).1 (hg he).2⟩
  exact (step_over hz ha T q).mono h.sub

theorem Five.least_field (h : Five) :
    ∃ N, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      General P → Over K P → N≤P.card → ∀ d s, Module.finrank ℚ K≤d →
        cap d<2*s → 5≤s → (lines P).card+s=2*P.card →
          ∀ L : IntermediateField ℚ ℝ, Over L P ↔ K≤L := by
  obtain ⟨N,hN⟩ := h.bounded_fragments
  refine ⟨N,?_⟩
  intro P K _ hg hp hn d s hk ht hs hm L
  obtain ⟨q,r,T,g,hf,hh,_,_,hK⟩ := hN P K hg hp hn d s hk ht hs hm
  refine ⟨fun hL => ?_,over_larger hp⟩
  have hr := hf.admissible.1
  have hw := Complex.isPrimitiveRoot_exp r (by omega)
  rw [hK _ hw]
  exact realCyclo_le (over_order (hh.over hL) hf.width hr) hw

end Directions.BandGap.Lift.Drop
