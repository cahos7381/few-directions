module

public import Addenda.Configurations.LiveTableMark

/-!
# An affine class can account for only finitely many of the marked ratios
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Ranging

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay Turn.Copy Cardinal
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
    {ι : Type} {a : ι} {f h : ι → ℝ}


theorem mobile_size (hP : Regular P) (hn : 5≤P.card)
    (hu : UnitSet (P.image F)) (ho : 1∈P.image F)
    (h : mobile (anchor ho) (angles (P.image F))) :
    𝔠≤Cardinal.mk (escaping P) := by
  obtain ⟨i,hi⟩ := h.many (normal ho)
  let B := values (anchor ho) (angles (P.image F)) i
  choose S hS hT using fun t : B => free_class hP hn hu ho t.property
  let c : B → escaping P := fun t => ⟨_,hT t⟩
  have hf (C : escaping P) : Cardinal.mk (c ⁻¹' {C}) ≤ ℵ₀ := by
    obtain ⟨G,D,_,he,_,hc⟩ := C.property
    obtain ⟨L,hL⟩ := he
    let Q := (P.image G).image L
    have hv : UnitSet Q := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact hL _ hx
    have hh (t : c ⁻¹' {C}) : Copy.point (t.val:ℝ)∈Moduli.ratios Q := by
      apply (hS t.val).ratio hn hv
      rw [show Q=(P.image G).image L from rfl,affineClass_image,hc]
      exact congrArg Subtype.val (show c t.val=C from t.property)
    have ht : Finite ↥(c ⁻¹' {C}) := by
      apply Finite.of_injective (fun t => (⟨_,hh t⟩ : Moduli.ratios Q))
      intro u v he
      exact Subtype.ext (Subtype.ext ((point_iff (value_mem u.val.property)
        (value_mem v.val.property)).mp (congrArg Subtype.val he)))
    exact (mk_lt_aleph0 _).le
  by_contra! hh
  have hl := mk_le_mk_mul_of_mk_preimage_le c hf
  rw [show Cardinal.mk B=𝔠 from hi] at hl
  exact (mul_lt_of_lt aleph0_lt_continuum.le hh aleph0_lt_continuum).not_ge hl

def crowded (P : Finset ℂ) := Cardinal.mk (escaping P)=𝔠 ∧ Cardinal.mk (realizations P)=𝔠

theorem size_iff : crowded P ↔ 𝔠≤Cardinal.mk (escaping P) := by
  refine ⟨fun h => h.1.ge,fun h => ?_⟩
  have hs := mk_le_mk_of_subset (escaping_sub (P:=P))
  have hu := (mk_le_mk_of_subset (realizations_sub (P:=P))).trans (Moduli.upper _ _)
  exact ⟨le_antisymm (hs.trans hu) h,le_antisymm hu (h.trans hs)⟩

def short (P : Finset ℂ) := ∃ N,0<N ∧ N≤tinyCost P.card ∧ FitsOrder P N

theorem size (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P) (hn : 5≤P.card)
    (h : ¬short P) : crowded P := by
  obtain ⟨F,T,ht,hu,ha⟩ := as_circle he (by omega)
  have hu' : UnitSet (P.image F) := by rw [ht];exact hu
  have hc : 1∈P.image F := by rw [ht];exact mem_coords.mpr ha
  refine size_iff.mpr (mobile_size ⟨?_,hx⟩ hn hu' hc ?_)
  · exact (show OnEllipse P from ⟨F,fun _ hy => hu' _ (mem_image_of_mem F hy)⟩).general
  by_contra hh
  obtain ⟨N,hN,hb,hf⟩ := small_roots hu' hc hh
  rw [card_image_of_injective _ F.injective] at hb
  exact h ⟨N,hN,hb,F,hf⟩

end Turn.Ranging

end Directions
