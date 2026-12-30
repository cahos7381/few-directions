/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearLarge
/-!
# Intrinsic completion, period and field in the upper half of the savings range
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

variable {L : IntermediateField ℚ ℝ} {U : PlaneMap}

/-- A new point on the same circle cannot preserve the directions of an
entire aperiodic stack. Test products with its first and last layers. -/
theorem saturated_layers (hq : 0<q) (ht : 0<t) (hg : ‖g‖=1) (ha : Aperiodic g)
    (hu : UnitSet Q) (hs : layers g t q ⊆ Q)
    (hm : (lines Q).card≤(lines (layers g t q)).card) :
    Q=layers g t q := by
  have hn := unit_ne hg
  have hw : products (layers g t q)=products Q := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨x,hx,y,hy,he,rfl⟩ := (mem_products (layers_unit ht hg)).mp hz
      exact (mem_products hu).mpr ⟨x,hs hx,y,hs hy,he,rfl⟩
    rw [prod_card,prod_card,←card_lines,←card_lines]
    exact hm
  apply Subset.antisymm _ hs
  intro z hz
  by_contra he
  have hprod (x : ℂ) (hx : x∈layers g t q) : z*x∈layers g t (2*q-1) := by
    have hx' : z*x∈products Q := (mem_products hu).mpr
      ⟨z,hz,x,hs hx,fun h => he (h ▸ hx),rfl⟩
    rw [←hw,mem_products (layers_unit ht hg)] at hx'
    obtain ⟨u,hu,v,hv,-,hh⟩ := hx'
    rw [←hh,←layers_mul ht hq]
    exact mul_mem_mul hu hv
  have hl := hprod 1 (layers_roots hq (one_mem_roots ht))
  rw [mul_one] at hl
  have hr := hprod (g^(q-1)) (mem_layers.mpr
    ⟨q-1,by omega,1,one_mem_roots ht,mul_one ..⟩)
  obtain ⟨i,hi,hi'⟩ := (layer_index ht hn).mp hl
  obtain ⟨j,hj,hj'⟩ := (layer_index ht hn).mp hr
  rw [mul_pow,hi',layer_power g t (q-1),←pow_add] at hj'
  have hij := (ha.distinct ht (3*q)).inj (pow_ne_zero _ hn) (by omega) (by omega) hj'
  exact he ((layer_index ht hn).mpr ⟨i,by omega,hi'⟩)

theorem Hull.ellipse_stack (h : Hull P Q) (he : OnEllipse Q)
    (hn : 5≤P.card) (hq : 0<q) (ht : 0<t) (hg : ‖g‖=1) (ha : Aperiodic g)
    (hs : P⊆chain T g t q) (hl : lines P=lines (chain T g t q)) :
    Q=chain T g t q := by
  have hx : OnEllipse (chain T g t q) := by
    refine ⟨T.symm,?_⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [AffineEquiv.symm_apply_apply]
    exact layers_unit ht hg _ hz
  have hf := h.maximal _ hs hx.general (by rw [hl])
  have hi := image_mono T.symm hf
  rw [chain,image_affine_symm] at hi
  have hu : UnitSet (Q.image T.symm) := by
    apply LinearBound.circle_determines (A:=layers g t q) _ (layers_unit ht hg)
      (he.onConic.image_affine T.symm)
    rw [inter_eq_right.mpr hi]
    have hc := card_le_card hs
    rw [chain,card_image_of_injective _ T.injective] at hc
    omega
  have hm : (lines (Q.image T.symm)).card≤(lines (layers g t q)).card := by
    rw [card_lines_affine,←h.same,hl,chain,card_lines_affine]
  exact (image_injective T.symm.injective) (by
    rw [chain,image_affine_symm]
    exact saturated_layers hq ht hg ha hu hi hm)

theorem Five.canonical (h : Five) :
    ∃ N, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) t s q r T g,
      N≤P.card → OrderBound K t → t<2*s → 5≤s → Fragment P K s q r T g →
        Hull P (chain T g r q) := by
  obtain ⟨N,hN⟩ := h.fragments
  refine ⟨max N 5,?_⟩
  intro P K t s q r T g hn hb ht hs hf
  have hm := hf.count hb ht (by omega)
  obtain ⟨k,j,U,w,hw,hh⟩ := (hN K t s hb ht hs P (by omega)).2
    hf.ellipse.general hf.over hm
  have he : OnEllipse (chain U w j k) := by
    refine ⟨U.symm,?_⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [AffineEquiv.symm_apply_apply]
    exact layers_unit (by have := hw.large;omega) hw.step.unit _ hz
  have hu := hh.ellipse_stack he (by omega) hf.width (by have := hf.large;omega)
    hf.step.unit ((hf.maximal hb ht).aperiodic hf.step) hf.sub (hf.same hb ht hs)
  rwa [←hu]

theorem Fragment.intrinsic (h : Fragment P K s q r T g) (h' : Fragment P L s k j U w)
    (ha : Aperiodic g) (ha' : Aperiodic w)
    (hh : Hull P (chain T g r q)) (hh' : Hull P (chain U w j k)) :
    r=j ∧ q=k := by
  have hr := h.admissible.1
  have hj := h'.admissible.1
  have he := congrArg Finset.card (hh.unique hh')
  rw [chain_card T _ (by omega) h.step.unit ha,chain_card U _ (by omega) h'.step.unit ha'] at he
  have h₁ := h.defect
  have h₂ := h'.defect
  have h₃ : r=j := by omega
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by omega : 0<r) he⟩

/-- There is at most one real number field of degree at most d supporting
the directions of the sample in any affine frame. -/
theorem Five.unique_field (h : Five) :
    ∃ N, ∀ (P : Finset ℂ) d s, General P → N≤P.card → cap d<2*s → 5≤s →
      (lines P).card+s=2*P.card →
      ∀ (K L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] [FiniteDimensional ℚ L],
        Module.finrank ℚ K≤d → Module.finrank ℚ L≤d → Over K P → Over L P → K=L := by
  obtain ⟨N,hN⟩ := h.bounded_fragments
  refine ⟨N,?_⟩
  intro P d s hg hn ht hs hm K L _ _ hk hl hp hp'
  obtain ⟨q,r,T,g,hf,hh,_,ha,hK⟩ := hN P K hg hp hn d s hk ht hs hm
  obtain ⟨k,j,U,w,hf',hh',_,ha',hL⟩ := hN P L hg hp' hn d s hl ht hs hm
  have hn' := hf.large
  have hn'' := hf'.large
  have he := hf.intrinsic hf' (ha.aperiodic (by omega)
    (hf.maximal (t:=cap d) (fun _ ha => (admissible_eligible hk ha).le_cap) ht).even)
    (ha'.aperiodic (by omega)
    (hf'.maximal (t:=cap d) (fun _ ha => (admissible_eligible hl ha).le_cap) ht).even) hh hh'
  obtain ⟨rfl,rfl⟩ := he
  have hw := Complex.isPrimitiveRoot_exp r (by omega)
  exact (hK _ hw).trans (hL _ hw).symm

end Directions.BandGap.Lift.Drop
