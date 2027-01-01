/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricModel
public import Toric31.Growth.CGShapeTorsion

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The upper estimate for finite off-axis templates in toric coordinates. -/

namespace ComplexGap

namespace Toric

open Label Levels Real Fibres
open scoped Pointwise Topology

variable {L E : Finset ℂ} {d f r : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}
  {T : Finset Point} {p z : Point} {κ a : ℝ} {v : Fin r → ℂ}

theorem finite_lattice (hL : ∀ x∈L,x≠0)
    (hs : ∀ x∈E,x∈Submodule.span (scalars L) (Set.range v)) :
    ∃ w : Fin r → ℂ, ∀ x∈E,x∈Submodule.span ℤ (Shape.Words L w) := by
  obtain ⟨u,hu⟩ := Shape.listing hL
  let y := fun i => (u i:ℂ)
  have hy : Set.range y=(L:Set ℂ) := by
    apply Eq.trans _ (congrArg (fun U : Finset ℂ => (U:Set ℂ)) hu)
    simp [Shape.values,y]
  have he : field y=scalars L := by rw [field,scalars,hy]
  have hm : ∀ x∈E,x∈Submodule.span (field y) (Set.range v) := by rw [he];exact hs
  obtain ⟨w,hw⟩ := Free.lattice_cover hm
  refine ⟨w,fun x hx => ?_⟩
  rw [←hu,Shape.words_eq]
  exact hw x hx

theorem coefficients (hL : ∀ x∈ratios T p,x≠0) (z : Point) :
    ∃ v : Fin (rank T p z) → ℂ,
      ∀ g∈family T p z,g.2∈Submodule.span ℤ (Shape.Words (ratios T p) v) := by
  obtain ⟨v,_,hv,_⟩ := selection T p z
  have hs : ∀ x∈samples T p z,x∈Submodule.span (scalars (ratios T p)) (Set.range v) :=
    fun x hx => by rw [hv];exact Submodule.subset_span hx
  obtain ⟨w,hw⟩ := finite_lattice hL hs
  refine ⟨w,fun g hg => ?_⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
  exact hw _ (mem_image_of_mem (twist p z) hu)

theorem rate_eq (hf : 0<f) (d r : ℕ) (κ : ℝ) :
    r*((f.totient:ℝ)/f)*(f*κ)*(d:ℝ)^(d-1)=rate d f r κ := by
  unfold rate
  field_simp

theorem upper (h : Base T p z) (hc : Coordinates (ratios T p) q f B)
    (hd : 0<d) (hκ : 0<κ) (hg : Shape.Asymptotic (ratios T p) d ((f:ℝ)*κ))
    (ha : rate d f (rank T p z) κ<a) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ Free.value d k (excess A T)<a := by
  let ε := (a-rate d f (rank T p z) κ)/2
  have he : 0<ε := by unfold ε;linarith
  obtain ⟨v,hv⟩ := coefficients hc.nonzero z
  have hs : ∀ g∈family T p z,g.1∈insert 1 (ratios T p) := by
    intro g hg
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
    exact mem_insert_of_mem (mem_image_of_mem (fun w : Point => p.2/w.2) hw)
  have hm : 0<(f:ℝ)*κ := mul_pos (Nat.cast_pos.mpr hc.pos) hκ
  have hu := shape_torsion_upper hd hm hg hc.nonzero hc.pos hc.roots v hs hv he
    (W.image (coord p z))
  rw [rate_eq hc.pos] at hu
  filter_upwards [hu,Free.add_overhead d T.card (T.card^2) he,
    loglog_top.eventually (eventually_gt_atTop 0)] with k hk hh hl
  obtain ⟨X,hX,hk',hb⟩ := hk
  obtain ⟨A,hw,hA,ht⟩ := h.decode hX
  refine ⟨A,hw,hA.trans hk',lt_of_le_of_lt (Free.value_mono hl ht d) ?_⟩
  refine lt_of_lt_of_le (hh _ (hk' ▸ Free.crude T p z X)) ?_
  change Free.value d k (leakage T p z X) ≤ rate d f (rank T p z) κ+ε at hb
  unfold ε at hb ⊢
  linarith only [hb]

end Toric

end ComplexGap

end Directions.Critical
