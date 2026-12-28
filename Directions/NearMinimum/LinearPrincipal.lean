module

public import Directions.NearMinimum.LinearLocus
public import Directions.NearMinimum.LinearAdjoin

/-!
# The shape of all exceptions without general position
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {P A V B : Finset ℂ} {D : ℕ}

/-- The nonzero exceptions have at most D−1 pairs of possible locations
in coordinates where the conic has standard form. -/
structure Principal (P B : Finset ℂ) (f : ℂ → Prop) (D : ℕ) : Prop where
  standard : Standard f
  sub : B ⊆ P
  onCurve : ∀ x ∈ B, f x
  offCurve : ∀ x ∈ P \ B, ¬f x
  count : (((P \ B).erase 0).image symmetry).card < D

namespace Principal

variable {f : ℂ → Prop} (g : Principal P B f D)

include g

theorem gen : General B := g.standard.general g.onCurve

theorem conic : OnConic B := g.standard.conic g.onCurve

theorem bound : P.card ≤ B.card+2*(D-1)+1 := by
  have hr := g.count
  have hc := pairs_card ((P \ B).erase 0)
  have he := card_sdiff_add_card_eq_card g.sub
  have he' : (P \ B).card ≤ ((P \ B).erase 0).card+1 := by rw [card_erase_eq_ite];split <;> omega
  omega

theorem full (h : B.card+2*(D-1)+1 ≤ P.card) :
    0 ∈ P \ B ∧ SymmetricAtZero (P \ B) ∧ (((P \ B).erase 0).image symmetry).card = D-1 := by
  let E := (P \ B).erase 0
  have hr : (E.image symmetry).card < D := g.count
  have hc := pairs_card E
  have he := card_sdiff_add_card_eq_card g.sub
  have h₀ : 0 ∈ P \ B := by
    by_contra ht
    unfold E at hr hc
    rw [erase_eq_of_notMem ht] at hr hc
    omega
  have hE : E.card+1 = (P \ B).card := card_erase_add_one h₀
  refine ⟨h₀,?_,by change (E.image symmetry).card = _;omega⟩
  intro x hx
  by_cases h' : x = 0
  · rwa [h',neg_zero]
  by_contra hn
  have hn' : -x ∉ E := fun ht => hn (mem_erase.mp ht).2
  have hq : symmetry (-x) = symmetry x := neg_sq _
  have h₁ := pairs_card (insert (-x) E)
  rw [card_insert_of_notMem hn',image_insert,hq,insert_eq_of_mem
    (mem_image_of_mem symmetry (show x ∈ E from mem_erase.mpr ⟨h',hx⟩))] at h₁
  omega

theorem centered (h : B.card+2*(D-1)+1 ≤ P.card) :
    f = (fun z => ‖z‖ = 1) ∨ f = Hyp := by
  rcases g.standard with h₁|h₁|h₁
  · exact Or.inl h₁
  · exact False.elim (g.offCurve 0 (g.full h).1 (by simp [h₁,Par]))
  exact Or.inr h₁

end Principal

theorem principal_of_two_thirds (hg : General A) (hs : A ⊆ P) (he : OnConic A) (hd : 2 ≤ D)
    (hl : 2*P.card ≤ 3*A.card) (hn : 9000000*D^7 ≤ P.card) (hm : (lines P).card ≤ D*P.card) :
    ∃ (F : PlaneMap) (f : ℂ → Prop) (B : Finset ℂ), A.image F ⊆ B ∧ Principal (P.image F) B f D := by
  have h₁ := Nat.one_le_pow 7 D (by omega)
  obtain ⟨F,f,B,hf,hb,ha,hu,ho⟩ := standard_core hg hs he (by omega)
  have h₂ := card_le_card ha
  rw [card_image_of_injective _ F.injective] at h₂
  have h₃ : 6000000*D^7 ≤ B.card := by omega
  have h₄ : 2*(P.image F).card ≤ 3*B.card := by rw [card_image_of_injective _ F.injective];omega
  have h₅ : (codes (P.image F)).card ≤ D*(P.image F).card := by
    rwa [card_codes_affine,←card_lines,card_image_of_injective _ F.injective]
  have h := size_of_core (hf.general hu) hb hd h₃ h₄ h₅
  have hx := (hf.intersections h hu ho).orbits hd (hf.general hu) hb h₃ h₄ h₅
  exact ⟨F,f,B,ha,hf,hb,hu,ho,hx⟩

theorem principal (hd : 2 ≤ D) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hn : 9000000*D^7 ≤ P.card) (hm : (lines P).card ≤ D*P.card)
    (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7) :
    ∃ (F : PlaneMap) (f : ℂ → Prop) (B : Finset ℂ), Principal (P.image F) B f D := by
  have h₀ := Nat.one_le_pow 7 D (by omega)
  have h₁ := hm.trans (Nat.mul_le_mul_right P.card (show D ≤ 2*((D+1)/2) by omega))
  obtain ⟨A,hA,W,_,hg,he,_,hl⟩ := Views.two_thirds_cross (by omega) (by omega)
    ((Third.cross_le hs (Subset.refl _)).trans h₁) (card_le_card hs) hv ht
  obtain ⟨q,hq,hq'⟩ := Corners.on_conic.mp he
  have he' : OnConic A := Corners.on_conic.mpr ⟨q,hq,fun _ hx => hq' _ (mem_union_left _ hx)⟩
  obtain ⟨F,f,B,_,h⟩ := principal_of_two_thirds (hg.mono subset_union_left) hA he' hd hl hn hm
  exact ⟨F,f,B,h⟩


open Corners

variable {f : ℂ → Prop}

theorem Standard.equation (hf : Standard f) : ∃ q : Coeff, ∀ x, eval x q = 0 ↔ f x := by
  rcases hf with rfl|rfl|rfl
  · refine ⟨![1,0,1,0,0,-1],fun x => ?_⟩
    change quadValue 1 0 1 0 0 (-1) x = 0 ↔ ‖x‖ = 1
    have h := normSq_eq_norm_sq x
    rw [normSq_apply] at h
    unfold quadValue
    constructor <;> intro hx <;> nlinarith [norm_nonneg x]
  · refine ⟨![1,0,0,0,-1,0],fun x => ?_⟩
    change quadValue 1 0 0 0 (-1) 0 x = 0 ↔ Par x
    unfold quadValue Par
    constructor <;> intro hx <;> linarith
  refine ⟨![0,1,0,0,0,-1],fun x => ?_⟩
  change quadValue 0 1 0 0 0 (-1) x = 0 ↔ Hyp x
  unfold quadValue Hyp
  constructor <;> intro hx <;> linarith

theorem Principal.contains (g : Principal P B f D) (ha : A ⊆ P)
    (he : OnConic A) (hc : 5 ≤ (A ∩ B).card) : A ⊆ B := by
  obtain ⟨q,hq⟩ := g.standard.equation
  have hb : ∀ x ∈ B, eval x q = 0 := fun x h => (hq x).mpr (g.onCurve _ h)
  intro x hx
  by_contra hn
  obtain ⟨p,hp,hp'⟩ := on_conic.mp he
  have ht : OnConic (insert x (A ∩ B)) := by
    apply on_conic.mpr
    refine ⟨p,hp,fun y hy => hp' y ?_⟩
    exact (insert_subset hx inter_subset_left) hy
  have hz : eval x q ≠ 0 := fun h => g.offCurve x (mem_sdiff.mpr ⟨ha hx,hn⟩) ((hq x).mp h)
  have := limit g.gen hb inter_subset_right ht hz
  omega

theorem Principal.dominates (g : Principal P B f D) (ha : A ⊆ P)
    (he : OnConic A) (hc : 2*D+3 < A.card) : A ⊆ B := by
  apply g.contains ha he
  have h₁ := card_le_card (sdiff_subset_sdiff ha (Subset.refl B))
  have h₂ := card_sdiff_add_card_inter A B
  have h₃ := card_sdiff_add_card_eq_card g.sub
  have h₄ := g.bound
  have h₅ := g.count
  omega

theorem arbitrary (hd : 2 ≤ D) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hn : 9000000*D^7 ≤ P.card) (hm : (lines P).card ≤ D*P.card)
    (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7) :
    ∃ A ⊆ P, General A ∧ OnConic A ∧ P.card ≤ A.card+2*(D-1)+1 ∧
      ∀ U ⊆ P, OnConic U → 2*D+3 < U.card → U ⊆ A := by
  obtain ⟨F,f,B,h⟩ := principal hd hs hv hn hm ht
  refine ⟨B.image F.symm,?_,h.gen.image_affine F.symm,h.conic.image_affine F.symm,?_,?_⟩
  · have := image_mono F.symm h.sub
    rwa [image_affine_symm] at this
  · have := h.bound
    rwa [card_image_of_injective _ F.symm.injective,←card_image_of_injective P F.injective]
  intro U hu hU hc
  have := image_mono F.symm (h.dominates (image_mono F hu) (hU.image_affine F)
    (by rwa [card_image_of_injective _ F.injective]))
  rwa [image_affine_symm] at this

end LinearBound

end Directions
