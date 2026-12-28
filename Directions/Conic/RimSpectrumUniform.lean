module

public import Directions.Conic.RimSpectrumLimit

/-!
# Equivalence between the nonexistence of escaping samples and the full uniform classification
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimSpectrum

open scoped Classical Pointwise
open Wiring Wiring.Sectors Turn Turn.Petals Jet Corners
variable {n m h : ℕ} {P A : Finset ℂ} {p g : ℂ} {F : PlaneMap}

theorem uniform_of_no_escape (he : ¬Escape) : ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, Conclusions η N := by
  obtain ⟨δ,hδ,M,h⟩ := escape_iff.mp he
  let η := min δ (1/10)
  have hη : 0<η := lt_min hδ (by norm_num)
  have he' : η≤1/10 := min_le_right ..
  obtain ⟨K,hK⟩ := covers_first hη
  let N := max K M
  have chief {P : Finset ℂ} (hg : General P) (hn : N≤P.card)
      (hm : InBand η P.card (lines P).card) : Chief P 2 :=
    h P hg (max_le_iff.mp hn).2 (hm.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (min_le_left ..) _) (Nat.cast_nonneg _)))
  have big {n : ℕ} (hn : N≤n) : 2000≤n ∧ InBand η n (3*firstOrder n) :=
    hK n (max_le_iff.mp hn).1
  refine ⟨η,hη,N,?_,?_,?_,?_,?_⟩
  · intro P hg hn hm
    exact ViewPencils.chief_fits hg (big hn).1 hm (chief hg hn (covers_low hη (by omega)))
  · intro P hg hn hm
    have hc := chief hg hn (covers_low hη (by omega))
    constructor
    · exact equality_residue (big hn).1 hg hc hm
    rintro ⟨hr,hf⟩
    exact ((equality (big hn).1).mpr
      ⟨P.card/2,Nat.odd_iff.mpr (by omega),by omega,hf⟩).2.2.2
  · intro P hn m hm
    rw [←classification (big hn).1 (narrow he' hm)]
    constructor
    · rintro ⟨hg,rfl,hf⟩
      exact ⟨hg,chief hg hn hm,rfl,hf⟩
    rintro ⟨hg,-,hl,hf⟩
    exact ⟨hg,hl,hf⟩
  · intro n hn m hm
    rw [←spectrum (big hn).1 (narrow he' hm)]
    constructor
    · rintro ⟨P,rfl,hg,rfl,hf⟩
      exact ⟨P,rfl,hg,chief hg hn hm,rfl,hf⟩
    rintro ⟨P,hp,hg,-,hl,hf⟩
    exact ⟨P,hp,hg,hl,hf⟩
  intro n hn
  obtain ⟨ha,hb⟩ := big hn
  refine ⟨first_example ha,?_⟩
  rintro m ⟨P,rfl,hg,rfl,hf⟩
  by_contra! hx
  have hm : InBand η P.card (lines P).card := (Nat.cast_le.mpr hx.le).trans hb
  exact hx.not_ge ((first_minimum ha).2 ⟨P,rfl,hg,chief hg hn hm,rfl,hf⟩)

theorem no_escape_of_uniform {η : ℝ} {N : ℕ} (hη : 0<η) (hu : Conclusions η N) :
    ¬Escape := by
  apply escape_iff.mpr
  let ε := min η (1/10)
  refine ⟨ε,lt_min hη (by norm_num),max N 2000,?_⟩
  intro P hg hn hm
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  by_cases hf : fits P
  · exact ⟨P,Subset.rfl,conic_of_fits (by omega) hf,by omega,fun _ h _ _ => h⟩
  have hm' : InBand η P.card (lines P).card := hm.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (min_le_left ..) _) (Nat.cast_nonneg _))
  have hq := (hu.forms P hn _ hm').mp ⟨hg,rfl,hf⟩
  exact ((classification hn' (narrow (min_le_right ..) hm)).mpr hq).2.1

end RimSpectrum

end Directions
