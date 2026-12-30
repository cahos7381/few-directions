/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticeRow

public import Lift30.Fields.LatticeTail

/-!
# The arithmetic obstruction for a sampled row

No positive fraction can be integral outside a fixed finite set of places
once the empirical distributions at the remaining places and non-primary
embeddings are tight. The comparison applies separately at each large T.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.LatticeGap

variable {I K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}
    {C : Chart} {Q : I → K × K} {f : I → ℂ} {Y : Finset I}

def Chart.onSet (C : Chart) (σ : K →ₐ[ℚ] ℝ) (Q : I → K × K)
    (f : I → ℂ) (Y : Finset I) : Prop :=
  ∃ t : ℂ, ∀ i ∈ Y,
    (f i).re = t.re + C.a*σ (Q i).1 + C.b*σ (Q i).2 ∧
    (f i).im = t.im + C.c*σ (Q i).1 + C.d*σ (Q i).2

theorem Chart.realizes_of_window {D : ℕ} {B : ℝ}
    (h : C.onSet σ Q f Y) {Z : Finset I} (hZ : Z ⊆ Y)
    (hz : ∀ i ∈ Z, Window σ D B (Q i)) : C.realizes σ D B (Z.image f) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact ⟨_,_,(hz i hi).1,(hz i hi).2,ht i (hZ hi)⟩

end Directions.LatticeGap

namespace Directions.BandGap.Escape28.Shift

open LatticeGap

variable {I K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}
    {P : ℕ → Finset I} {Q : I → K × K} {N : ℕ}
    {F : ℕ → Finset ℂ} {m : ℤ → ℕ} {W A : ℕ}

theorem Samples.no_exterior_uniform (h : Samples F m W A)
    (hf : FiniteTight P Q N) (ha : ArchTight P Q σ) (L : ℝ) (q : ℕ) :
    ∀ᶠ T in atTop, (F T).card ≤ (P T).card →
      ∀ (C : Chart), C.loss ≤ L → ∀ Y ⊆ P T, ∀ f : I → ℂ, Y.image f ⊆ F T →
      Set.InjOn f Y → C.onSet σ Q f Y → (∀ i ∈ Y, Exterior N (Q i)) →
      q*Y.card < (P T).card := by
  obtain ⟨D,hD,B,hB,hw⟩ := window_fraction hf ha q
  filter_upwards [hw,h.no_lattice_uniform σ hD hB L (2*q)]
    with T ht hn hc C hC Y hY f hin hi hr he
  by_contra! hh
  obtain ⟨Z,hZ,hz,hwin⟩ := ht Y hY hh he
  have hs := hn C hC (Z.image f) ((image_subset_image hZ).trans hin)
    (Chart.realizes_of_window hr hZ hwin)
  rw [card_image_of_injOn (hi.mono hZ)] at hs
  exact hs.not_ge (hc.trans hz)

theorem Samples.no_exterior {f : I → ℂ}
    (h : Samples (fun T => (P T).image f) m W A)
    (hf : FiniteTight P Q N) (ha : ArchTight P Q σ)
    (hi : Function.Injective f) (C : Chart) (hr : ∀ᶠ T in atTop, C.onSet σ Q f (P T)) (q : ℕ) :
    ∀ᶠ T in atTop, q*((P T).filter fun i => Exterior N (Q i)).card < (P T).card := by
  filter_upwards [h.no_exterior_uniform hf ha C.loss q,hr] with T ht hT
  let Y := (P T).filter fun i => Exterior N (Q i)
  have hY : Y ⊆ P T := filter_subset ..
  refine ht card_image_le C le_rfl Y hY f (image_subset_image hY) hi.injOn ?_
    (fun i hy => (mem_filter.mp hy).2)
  obtain ⟨t,ht⟩ := hT
  exact ⟨t,fun i hy => ht i (hY hy)⟩

end Directions.BandGap.Escape28.Shift
