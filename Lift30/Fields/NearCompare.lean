/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearDihedral
/-!
# Affine classification of fragments with arbitrary deletion patterns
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

variable {L : IntermediateField ℚ ℝ} {U : PlaneMap} {t' s' : ℕ}

def holes (P : Finset ℂ) (T : PlaneMap) (g : ℂ) (r q : ℕ) :=
  layers g r q \ P.image T.symm

theorem Fragment.holes_card (h : Fragment P K s q r T g) (ha : Aperiodic g) :
    2*(holes P T g r q).card+s=r := by
  have hs := image_mono T.symm h.sub
  rw [chain,image_affine_symm] at hs
  have hr : 0<r := by have := h.large;have := h.admissible.1;omega
  rw [holes,card_sdiff_of_subset hs,card_image_of_injective _ T.symm.injective,
    layers_size hr (unit_ne h.step.unit) (ha.distinct hr q) le_rfl]
  exact h.defect

theorem Fragment.parameters (h : Fragment P K s q r T g) (h' : Fragment Q L s' k j U w)
    (hb : OrderBound K t) (ht : t<2*s) (hs : 5≤s)
    (hb' : OrderBound L t') (ht' : t'<2*s') (hs' : 5≤s')
    (hh : Hull P (chain T g r q)) (hh' : Hull Q (chain U w j k))
    (he : affineClass P=affineClass Q) :
    s=s' ∧ r=j ∧ q=k := by
  obtain ⟨F,rfl⟩ := affineClass_eq_iff.mp he
  have h₀ := card_image_of_injective P F.injective
  have h₁ := h.count hb ht (by omega)
  have h₂ := h'.count hb' ht' (by omega)
  rw [card_lines_affine,h₀] at h₂
  have ha := (h.maximal hb ht).aperiodic h.step
  have ha' := (h'.maximal hb' ht').aperiodic h'.step
  have hr := h.admissible.1
  have hj := h'.admissible.1
  have hm := congrArg Finset.card ((hh.affine F).unique hh')
  rw [card_image_of_injective _ F.injective,chain_card T _ (by omega) h.step.unit ha,
    chain_card U _ (by omega) h'.step.unit ha'] at hm
  have h₃ := h.defect
  have h₄ := h'.defect
  have hv : r=j := by omega
  subst j
  exact ⟨by omega,rfl,Nat.eq_of_mul_eq_mul_right (by omega : 0<r) hm⟩

theorem Fragment.compare (h : Fragment P K s q r T g) (h' : Fragment Q L s' k j U w)
    (hb : OrderBound K t) (ht : t<2*s) (hs : 5≤s)
    (hb' : OrderBound L t') (ht' : t'<2*s') (hs' : 5≤s')
    (hh : Hull P (chain T g r q)) (hh' : Hull Q (chain U w j k)) :
    affineClass P=affineClass Q ↔ r=j ∧ q=k ∧
      DihedralMatch g w r q (holes P T g r q) (holes Q U w j k) := by
  by_cases hv : r=j ∧ q=k
  · obtain ⟨rfl,rfl⟩ := hv
    have ha := (h.maximal hb ht).aperiodic h.step
    have ha' := (h'.maximal hb' ht').aperiodic h'.step
    have hf := hh.affine T.symm
    have hf' := hh'.affine U.symm
    rw [chain,image_affine_symm] at hf hf'
    have he := hf.coupled hf'
    rw [affineClass_image,affineClass_image,coupled_match (hs.trans h.large) h.width
      h.step.unit h'.step.unit ha ha'] at he
    exact he.trans ⟨fun hm => ⟨rfl,rfl,hm⟩,fun hm => hm.2.2⟩
  constructor
  · intro he
    exact (hv (h.parameters h' hb ht hs hb' ht' hs' hh hh' he).2).elim
  exact fun he => (hv ⟨he.1,he.2.1⟩).elim

/-- After comparing r and q, there are at most 2r possible motions for the
holes. The two stack orientations are identified by complex conjugation. -/
theorem Five.matching (h : Five) :
    ∃ N, ∀ {P Q : Finset ℂ} {K L : IntermediateField ℚ ℝ} {t s q r t' s' k j : ℕ}
      {T U : PlaneMap} {g w : ℂ},
      N≤P.card → N≤Q.card → OrderBound K t → t<2*s → 5≤s →
      OrderBound L t' → t'<2*s' → 5≤s' →
      Fragment P K s q r T g → Fragment Q L s' k j U w →
      (affineClass P=affineClass Q ↔ r=j ∧ q=k ∧
        DihedralMatch g w r q (holes P T g r q) (holes Q U w j k)) := by
  obtain ⟨N,hN⟩ := h.canonical
  refine ⟨N,?_⟩
  intro P Q K L t s q r t' s' k j T U g w hn hn' hb ht hs hb' ht' hs' hf hf'
  exact hf.compare hf' hb ht hs hb' ht' hs' (hN _ _ _ _ _ _ _ _ hn hb ht hs hf)
    (hN _ _ _ _ _ _ _ _ hn' hb' ht' hs' hf')

end Directions.BandGap.Lift.Drop

