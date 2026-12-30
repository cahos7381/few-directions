/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearOrder
/-!
# Geometric progressions at periods maximal under divisibility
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

structure MaximalPack (P : Finset ℂ) (K : IntermediateField ℚ ℝ)
    (q t : ℕ) (F : PlaneMap) : Prop where
  size : P.card=q*t
  saving : (lines P).card+t=2*P.card
  large : 5≤t
  maximal : MaxOrder K t
  unit : UnitSet (P.image F)
  exact : Exact (codes (P.image F)) t
  periodic : Periodic (P.image F) t

theorem OrbitFill.pack (h : OrbitFill P Q K q r F)
    (hr : 5≤r) (hm : MaxOrder K r) : MaximalPack Q K q r F :=
  ⟨h.size,by rw [←h.hull.same];exact h.saving,hr,hm,h.unit,h.exact,h.periodic⟩

theorem MaxOrder.aperiodic (hl : MaxOrder K t) (h : UnitStep K t g) : Aperiodic g := by
  obtain ⟨w,hw,hg⟩ := h.axes
  obtain ⟨_,hu,ha⟩ := axes_primitive hl.admissible hw
  exact fun _ hm he => h.outside (hl.torsion hu hw ha hg hm he)

theorem MaxOrder.step (h : MaxOrder K t) : ∃ g, UnitStep K t g := by
  have ht := h.admissible.1
  obtain ⟨_,w,hw,_⟩ := h.admissible
  obtain ⟨g,hg,ha,hd⟩ := many_steps (axes_primitive h.admissible hw).2.1 (primitive_im (by omega) hw)
    (by omega : 0<t) 2
  exact ⟨g,hg,fun e => hd 1 (by decide) (by decide) (by rw [pow_one,e]),w,hw,ha⟩

theorem MaxOrder.stack (hl : MaxOrder K t) (h : UnitStep K t g) (hq : 2≤q) :
    Stack g t q := by
  have := hl.admissible.1
  exact ⟨h.unit,(hl.aperiodic h).distinct (by omega) _,hq,by omega⟩

theorem MaximalPack.square (h : MaximalPack P K q t F) :
    codes (P.image F) = ((P.image F) * (P.image F)).image (-·) := by
  have ht := h.large
  have hb := h.saving
  exact (unit_frame h.unit
    (by rw [card_lines_affine,card_image_of_injective _ F.injective];omega)).1

theorem MaximalPack.product (h : MaximalPack P K q t F) (hx : x∈P.image F) (hy : y∈P.image F) :
    -(x*y)∈codes (P.image F) := by
  rw [h.square]
  exact mem_image_of_mem _ (mul_mem_mul hx hy)

theorem MaximalPack.ratio_axes (h : MaximalPack P K q t F) (hp : Over K P) (hw : IsPrimitiveRoot w t)
    (hx : x∈P.image F) (hy : y∈P.image F) : Axes K w.im (x/y) := by
  have ht := h.large
  have h₀ : 0<t := by omega
  have ha := h.maximal.admissible
  have hw' := (mem_roots h₀).mpr hw.pow_eq_one
  have hu := roots_unit h₀ hw'
  have hz := h.product hy hy
  have hwz := h.exact.periodic _ hw' _ hz
  have hi : (x/y)*(-(y*y))∈codes (P.image F) := by
    rw [mul_neg,←mul_assoc,div_mul_cancel₀ _ (unit_ne (h.unit _ hy))]
    exact h.product hx hy
  have hj := h.exact.periodic _ hw' _ hi
  have hxy : ‖x/y‖=1 := by rw [norm_div,h.unit _ hx,h.unit _ hy,div_one]
  have hr := real_square hp F hu (hw.ne_one (by omega)) (axes_primitive ha hw).1 hxy hz hwz hi hj
  refine axes_of_mul_re ha hw hr ?_
  rw [←mul_assoc] at hj
  exact real_square hp F hu (hw.ne_one (by omega)) (axes_primitive ha hw).1
    (by rw [norm_mul,hu,hxy,one_mul]) hz hwz hj (h.exact.periodic _ hw' _ hj)

theorem MaximalPack.torsion (h : MaximalPack P K q t F) (hp : Over K P)
    (hx : x∈P.image F) (hy : y∈P.image F) (hm : 0<m) (he : (x/y)^m=1) :
    (x/y)^t=1 := by
  obtain ⟨_,w,hw,_⟩ := h.maximal.admissible
  obtain ⟨_,hu,ha⟩ := axes_primitive h.maximal.admissible hw
  exact h.maximal.torsion hu hw ha (h.ratio_axes hp hw hx hy) hm he

namespace MaximalPack

variable (h : MaximalPack P K q t F) (hp : Over K P)
include h hp

theorem phase_iff (hx : x ∈ P.image F) (hy : y ∈ P.image F) :
    Corona.phase x = Corona.phase y ↔ x^t = y^t := by
  rw [Corona.phase_eq (h.unit _ hx) (h.unit _ hy)]
  have ht := h.large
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
  have ht : 0 < t := by have := h.large;omega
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
  have hh := h.large
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0<t)
  rw [← he,Corona.classes,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hs => (h.cell_size hp hs).symm

theorem common (hq : 2≤q) : Common (P.image F) t := by
  have ht := h.large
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
  have ht := h.large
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
  obtain ⟨g,hg⟩ := h.maximal.step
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
  obtain ⟨_,w,hw,_⟩ := h.maximal.admissible
  have hj := h.ratio_axes hp hw ho.next ho.start
  rw [mul_comm a,mul_div_cancel_right₀ _ (unit_ne hf.anchor)] at hj
  refine ⟨a,g,ho.start,⟨hf.step,hf.infinite t (by have := h.large;omega),w,hw,hj⟩,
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

end MaximalPack

end Directions.BandGap.Lift.Drop
