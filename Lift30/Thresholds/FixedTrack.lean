/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedRatio
/-!
# A classification by unit steps in a quadratic extension of K
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

open scoped Pointwise
open Turn.Petals Turn.Wheel

structure UnitStep (K : IntermediateField ℚ ℝ) (t : ℕ) (g : ℂ) : Prop where
  unit : ‖g‖=1
  outside : g^t≠1
  axes : ∃ w : ℂ, IsPrimitiveRoot w t ∧ Axes K w.im g

theorem Largest.step (h : Largest K t) : ∃ g, UnitStep K t g := by
  have ht := h.six
  obtain ⟨_,w,hw,_⟩ := h.admissible
  obtain ⟨g,hg,ha,hd⟩ := many_steps (axes_primitive h.admissible hw).2.1 (primitive_im (by omega) hw)
    (by omega : 0<t) 2
  exact ⟨g,hg,fun e => hd 1 (by decide) (by decide) (by rw [pow_one,e]),w,hw,ha⟩

theorem UnitStep.aperiodic (h : UnitStep K t g) (hl : Largest K t) : Aperiodic g := by
  obtain ⟨w,hw,hg⟩ := h.axes
  obtain ⟨_,hu,ha⟩ := axes_primitive hl.admissible hw
  exact fun _ hm he => h.outside (hl.torsion hu hw ha hg hm he)

theorem axes_layers (hl : Largest K t)
    (hw : IsPrimitiveRoot w t) (hg : Axes K w.im g) (hx : x∈layers g t q) : Axes K w.im x := by
  obtain ⟨i,_,y,hy,rfl⟩ := mem_layers.mp hx
  have hu := (axes_primitive hl.admissible hw).2.1
  exact Axes.mul hu (Axes.pow hu hg i) (roots_axes hl.admissible hw hy)

theorem UnitStep.stack (h : UnitStep K t g) (hl : Largest K t) (hq : 2≤q) :
    Stack g t q := by
  have := hl.six
  exact ⟨h.unit,(h.aperiodic hl).distinct (by omega) _,hq,by omega⟩

theorem UnitStep.equiv {g' : ℂ} (h : UnitStep K t g) (h' : UnitStep K t g')
    (hl : Largest K t) (hq : 2≤q) (T U : PlaneMap) :
    affineClass (chain T g t q)=affineClass (chain U g' t q) ↔
      g^t=(g')^t ∨ g^t=((g')^t)⁻¹ := by
  rw [chain,chain,affineClass_image,affineClass_image]
  exact (h.stack hl hq).equiv (h'.stack hl hq)

namespace Peak

variable (h : Peak P K q t F) (hp : Over K P)
include h hp

theorem phase_iff (hx : x ∈ P.image F) (hy : y ∈ P.image F) :
    Corona.phase x = Corona.phase y ↔ x^t = y^t := by
  rw [Corona.phase_eq (h.unit _ hx) (h.unit _ hy)]
  have ht := h.largest.six
  constructor
  · rintro ⟨m,hm,he⟩
    have hz := unit_ne (h.unit _ hy)
    have ht' := h.torsion hp hx hy hm (by rw [div_pow,he,div_self (pow_ne_zero _ hz)])
    rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hz)] at ht'
  exact fun he => ⟨t,by omega,he⟩

theorem orbit (s : ℝ) : InOrbit (cell (P.image F) s) t := by
  intro x hx y hy
  obtain ⟨hx,he⟩ := mem_cell.mp hx
  obtain ⟨hy,hf⟩ := mem_cell.mp hy
  exact (h.phase_iff hp hx hy).mp (he.trans hf.symm)

theorem cell_size {s : ℝ} (hs : s ∈ (P.image F).image Corona.phase) :
    (cell (P.image F) s).card = t := by
  have ht : 0 < t := by have := h.largest.six;omega
  apply le_antisymm ((h.orbit hp s).card ht fun x hx => h.unit x (mem_cell.mp hx).1)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  refine le_trans (layer_size ht (unit_ne (h.unit _ hx))).ge (card_le_card ?_)
  intro y hy
  have hh := layer_sub h.periodic hx hy
  refine mem_cell.mpr ⟨hh,(h.phase_iff hp hh hx).mpr ?_⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  rw [mul_pow,(mem_roots ht).mp hu,one_mul]

theorem width : Corona.classes (P.image F) = q := by
  have he := sum_card_fiberwise_eq_card_filter (P.image F) ((P.image F).image Corona.phase) Corona.phase
  rw [filter_true_of_mem (fun _ hz => mem_image_of_mem Corona.phase hz),
    card_image_of_injective _ F.injective,h.size] at he
  have hh := h.largest.six
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0<t)
  rw [← he,Corona.classes,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hs => (h.cell_size hp hs).symm

theorem common (hq : 2≤q) : Common (P.image F) t := by
  have ht := h.largest.six
  refine ⟨h.unit,by omega,by rwa [h.width hp],?_,fun s _ => h.orbit hp s,?_⟩
  · have hn : (lines (P.image F)).card+t=2*(P.image F).card := by
      rw [card_lines_affine,card_image_of_injective _ F.injective,h.saving]
    rw [card_lines,h.square,card_image_of_injective _ neg_injective] at hn
    omega
  intro s hs r hr _
  rw [h.cell_size hp hs,h.cell_size hp hr]
  omega

omit hp in
theorem single (hq : q≤1) :
    ∃ a g, a∈P.image F ∧ UnitStep K t g ∧ P.image F = Corona.stack a g t q := by
  have ht := h.largest.six
  have hs := h.saving
  have he := h.size
  have hq' : q=1 := by
    by_contra! h₀
    rw [show q=0 by omega,zero_mul] at he
    omega
  subst q
  rw [one_mul] at he
  have hc : (P.image F).card=t := by rw [card_image_of_injective _ F.injective,he]
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<(P.image F).card)
  obtain ⟨g,hg⟩ := h.largest.step
  have h₁ : P.image F=layer t a := by
    symm
    exact eq_of_subset_of_card_le (layer_sub h.periodic ha)
      (by rw [hc,layer_size (by omega) (unit_ne (h.unit _ ha))])
  refine ⟨a,g,ha,hg,?_⟩
  rw [h₁]
  ext y
  rw [mem_stack]
  constructor
  · intro hy
    refine ⟨0,by decide,?_⟩
    rw [pow_zero,mul_one]
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨u,hu,mul_comm ..⟩
  rintro ⟨i,hi,hy⟩
  rw [show i=0 by omega,pow_zero,mul_one] at hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨u,hu,mul_comm ..⟩

theorem stack :
    ∃ a g, a∈P.image F ∧ UnitStep K t g ∧ P.image F = Corona.stack a g t q := by
  by_cases hq : q≤1
  · exact h.single hq
  have hc := h.common hp (by omega)
  obtain ⟨a,g,ho⟩ := hc.track
  have hf := ho.frame hc
  have he := ho.containment hc
  rw [h.width hp] at hf he
  obtain ⟨_,w,hw,_⟩ := h.largest.admissible
  have hj := h.ratio_axes hp hw ho.next ho.start
  rw [mul_comm a,mul_div_cancel_right₀ _ (unit_ne hf.anchor)] at hj
  refine ⟨a,g,ho.start,⟨hf.step,hf.infinite t (by have := h.largest.six;omega),w,hw,hj⟩,
    eq_of_subset_of_card_le he ?_⟩
  rw [hf.stack_card,card_image_of_injective _ F.injective,h.size]

theorem chain :
    ∃ T g, UnitStep K t g ∧ P = Drop.chain T g t q := by
  obtain ⟨a,g,ha,hg,he⟩ := h.stack hp
  let H := multiplyBy a (unit_ne (h.unit _ ha))
  refine ⟨H.trans F.symm,g,hg,?_⟩
  have hs : P.image F = (layers g t q).image H := he
  rw [←image_affine_symm F P,hs,image_image]
  rfl

end Peak

end Directions.BandGap.Lift.Drop
