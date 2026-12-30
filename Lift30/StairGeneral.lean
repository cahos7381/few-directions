/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Background.Orders.Corona28Fold
public import Lift30.Background.Orders.Corona28Period
public import Lift30.Background.Results.JamisonLayerBudget
public import Lift30.Background.Structure.Bands28Window
public import Lift30.Flows.ProjectionMargin
public import Directions.Staircase.JamisonStaircase

/-!
# Exact spectrum and minimum degree for arbitrary configurations below two
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Projection.Exclusion

open Arithmetic Arithmetic.Stair Literal

variable {c α x : ℝ} {k n M Q : ℕ}

theorem reduces (h : Exclusion) (hc : c < 2) :
    ∃ N : ℕ, ∀ n M : ℕ, N ≤ n → (M:ℝ) ≤ c*n → Reduces FrameCount n M := by
  obtain ⟨N,hN⟩ := h.ellipse hc
  obtain ⟨N',hN'⟩ := seven hc
  refine ⟨max N N',?_⟩
  rintro n M hn hM K m hl ⟨P,rfl,hg,hp,rfl⟩
  rw [card_slopes] at hl ⊢
  have hm := (Nat.cast_le.mpr hl).trans hM
  have he := no_three_iff.mp hg
  exact hp.spectrum he (hN P he (by omega) hm) (hN' _ _ (by omega) hm)

theorem spectrum (h : Exclusion) (hc : c < 2) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → (m:ℝ) ≤ c*n → ∀ K : IntermediateField ℚ ℝ,
      (FrameCount K n m ↔ SpectrumTest K n m) ∧
      (FieldCount K n m ↔ SpectrumTest K n m) := by
  obtain ⟨N,hN⟩ := h.reduces hc
  obtain ⟨N',hN'⟩ := seven hc
  refine ⟨max N N',?_⟩
  intro n m hn hm K
  have hs := hN n m (by omega) hm
  have ht : SpectrumTest K n m → FieldCount K n m :=
    fun hw => hw.field (by have := hN' _ _ (by omega) hm;omega)
  exact ⟨⟨hs K m le_rfl,fun hw => (ht hw).frame⟩,hs.field K m le_rfl,ht⟩

theorem degree_spectrum (h : Exclusion) (hc : c < 2) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → (m:ℝ) ≤ c*n → ∀ d : ℕ,
      (HasCount FrameCount n m d ↔ ∃ t, SpectralOrder n m t ∧ t.totient ≤ 2*d) ∧
      (HasCount FieldCount n m d ↔ ∃ t, SpectralOrder n m t ∧ t.totient ≤ 2*d) := by
  obtain ⟨N,hN⟩ := h.reduces hc
  obtain ⟨N',hN'⟩ := seven hc
  refine ⟨max N N',?_⟩
  intro n m hn hm d
  have hf : HasCount FrameCount n m d → ∃ t, SpectralOrder n m t ∧ t.totient ≤ 2*d := by
    rintro ⟨K,hK,hd,he⟩
    obtain ⟨t,ht,ha,w,hw,htrace⟩ := (hN n m (by omega) hm K m le_rfl he).order
    have hp := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega)
      (degree_dvd K (by omega) hw htrace)
    exact ⟨t,ht,by omega⟩
  have ht : (∃ t, SpectralOrder n m t ∧ t.totient ≤ 2*d) → HasCount FieldCount n m d := by
    rintro ⟨t,ht,hφ⟩
    exact ht.realize hφ (by have := hN' _ _ (by omega) hm;omega)
  exact ⟨⟨hf,fun he => (ht he).frame⟩,fun he => hf he.frame,ht⟩

theorem minimum (h : Exclusion) (hc : c < 2) :
    ∃ N : ℕ, ∀ n M : ℕ, N ≤ n → n ≤ M → (M:ℝ) ≤ c*n →
      IsLeast {d | HasBudget FieldCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget FrameCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget ConvexCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget EllipseCount n M d} (degree n M) ∧
      Stair.Optimal n M (degree n M) := by
  obtain ⟨N,hN⟩ := h.reduces hc
  obtain ⟨N',hN'⟩ := seven hc
  refine ⟨max 60000000000000 (max N N'),?_⟩
  intro n M hn hM hm
  have hr := hN n M (by omega) hm
  have hb := hN' _ _ (by omega) hm
  obtain ⟨hf,ho⟩ := solve inclField hr.field (by omega) hM hb
  obtain ⟨hw,ho'⟩ := solve inclFrame hr (by omega) hM hb
  obtain ⟨hv,ho''⟩ := solve inclConvex (redConvex (by omega) hb) (by omega) hM hb
  rw [ho'.eq ho] at hw
  rw [ho''.eq ho] at hv
  refine ⟨hf,hw,hv,?_,ho⟩
  obtain ⟨t,ht,he,-⟩ := ho
  have hd : degree n M = t.totient / 2 := by change 2*degree n M = _ at he;omega
  refine ⟨hd.symm ▸ (ht.attain (by omega) hb).1,?_⟩
  exact fun d he => hf.2 (HasBudget.field he)

end Directions.BandGap.Lift.Rank.Projection.Exclusion
