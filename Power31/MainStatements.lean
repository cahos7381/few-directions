/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.FixedLine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Power

open Literal LinearBound Rank.Wild.Drawing

/-! Statements in plane coordinates, with the affine models made explicit. -/

variable {P X : Finset ℂ} {D : ℕ}

theorem Trace.full (g : Trace P X D) (hl : 5 ≤ X.card) :
    ∃ F : ℂ ≃ᵃ[ℝ] ℂ,
      (∀ z ∈ P, z ∈ X ↔ ‖F z‖ = 1) ∨
      (∀ z ∈ P, z ∈ X ↔ (F z).im = (F z).re^2) ∨
      (∀ z ∈ P, z ∈ X ↔ (F z).re * (F z).im = 1) := by
  obtain ⟨F,f,B,hf,hB,hX,hb,he⟩ := standard_core g.general g.sub g.conic hl
  have hu : B.image F.symm ⊆ P := by simpa only [image_affine_symm] using image_mono F.symm hB
  have ha : X ⊆ B.image F.symm := by
    simpa only [image_affine_symm] using image_mono F.symm hX
  have hh := g.contains _ hu ((hf.conic hb).image_affine F.symm)
    (by rw [inter_eq_right.mpr ha];exact hl)
  have ht (z : ℂ) (hz : z ∈ P) : z ∈ X ↔ f (F z) := by
    refine ⟨fun hx => hb _ (hX (mem_image_of_mem _ hx)),fun hx => hh ?_⟩
    have hi : F z ∈ B := by
      by_contra hi
      exact he _ (mem_sdiff.mpr ⟨mem_image_of_mem _ hz,hi⟩) hx
    exact mem_image.mpr ⟨F z,hi,F.symm_apply_apply z⟩
  refine ⟨F,?_⟩
  rcases hf with rfl|rfl|rfl
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  exact Or.inr (Or.inr ht)

theorem Trace.unique (g : Trace P X D) (hd : 1 ≤ D) (hn : 4*D+3 ≤ P.card) :
    ∀ Y ⊆ P, OnConic Y → X.card ≤ Y.card → Y = X := by
  intro Y hy hY hl
  have ht := g.overlap hy
  have hs := g.size
  exact eq_of_subset_of_card_le (g.contains Y hy hY (by omega)) hl

/-- Principal conic or a polynomial-size line. The first alternative
describes a full affine ellipse, parabola or hyperbola trace, gives the
sharp loss, and identifies the unique largest conic subset. -/
theorem principal_dichotomy (hd : 1 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, C < D+1 →
      ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → ((slopes P).card:ℝ) ≤ C*P.card →
        (∃ X ⊆ P, NoThreeCollinear X ∧
          (∃ F : ℂ ≃ᵃ[ℝ] ℂ,
            (∀ z ∈ P, z ∈ X ↔ ‖F z‖ = 1) ∨
            (∀ z ∈ P, z ∈ X ↔ (F z).im = (F z).re^2) ∨
            (∀ z ∈ P, z ∈ X ↔ (F z).re * (F z).im = 1)) ∧
          P.card ≤ X.card+(2*D-1) ∧
          (2 ≤ D → NoThreeCollinear P → P.card ≤ X.card+2*(D-1)) ∧
          (∀ Y ⊆ P, OnConic Y → 2*D+3 < Y.card → Y ⊆ X) ∧
          (∀ Y ⊆ P, OnConic Y → X.card ≤ Y.card → Y = X)) ∨
        ∃ Y ⊆ P, Collinear ℝ (Y : Set ℂ) ∧ (P.card:ℝ)^δ ≤ Y.card ∧ 2*D+1 < Y.card := by
  obtain ⟨k,hk,h⟩ := line_or_principal hd
  refine ⟨(k:ℝ)⁻¹,by positivity,?_⟩
  intro C hc
  obtain ⟨N,hN⟩ := h C hc
  refine ⟨N+4*D+3+(2*D+1)^k,?_⟩
  intro P hn hm
  rcases hN P (by omega) hm with ⟨⟨X,g⟩,_⟩|⟨⟨Y,hY,hy,hl⟩,_⟩
  · have hs := g.size
    refine Or.inl ⟨X,g.sub,no_three_iff.mpr g.general,g.full (by omega),g.size,
      fun hD hg => g.improved hD (no_three_iff.mp hg),?_,g.unique hd (by omega)⟩
    intro Y hy hY hh
    have ht := g.overlap hy
    exact g.contains _ hy hY (by omega)
  refine Or.inr ⟨Y,hY,hy,root_card hk hl,?_⟩
  by_contra! hh
  have := hl.trans (Nat.pow_le_pow_left hh k)
  omega

/-- Both sharp endpoints can occur on the same set, at every large size. -/
theorem simultaneous_sharpness (hd : 1 ≤ D) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ P : Finset ℂ, P.card = n ∧
      (slopes P).card ≤ D*n ∧ MaximumLine P (2*D+1) ∧
      IsGreatest {a | ∃ X ⊆ P, OnConic X ∧ X.card=a} (n-(2*D-1)) := by
  obtain ⟨_,_,h⟩ := dense_alternative hd (J:=1) le_rfl
  obtain ⟨N,hN⟩ := h D (by linarith)
  refine ⟨N+4*D+3,?_⟩
  intro n hn
  obtain ⟨P,rfl,hm,hb,Y,hy,hY,hs⟩ := sharp_line hd (show 2*D+2 ≤ n by omega)
  refine ⟨P,rfl,hm,⟨hb,Y,hy,hY,hs⟩,?_⟩
  rcases hN P (by omega) (by exact_mod_cast hm) with ⟨⟨X,g⟩,_⟩|⟨hf,_⟩
  · have hi := LineBound.of_general g.general (Y ∩ X) inter_subset_right
      (hY.subset (coe_subset.mpr inter_subset_left))
    have hh := card_inter_add_card_union Y X
    have h₁ := card_le_card (union_subset hy g.sub)
    have h₂ := g.size
    have he : X.card = P.card-(2*D-1) := by omega
    refine ⟨⟨X,g.sub,g.conic,he⟩,?_⟩
    rintro _ ⟨A,ha,hA,rfl⟩
    by_contra! ht
    have := g.unique hd (by omega) A ha hA (by omega)
    subst A
    omega
  exact (hf hb).elim

end Directions.BandGap.Lift.Power
