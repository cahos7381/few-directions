module

public import Directions.Margin.ChordMapFrame

/-!
# Reduction of all configurations in the uniform band to a circular form
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum
variable {η : ℝ} {N k : ℕ}

theorem centre_form (ho : Odd h) (h₀ : 0 ∈ P) (hs : P ⊆ model h)
    (hm : 5*(3*h) ≤ 8*P.card) (hn : 2000 ≤ P.card) : Form P (3*h) := by
  have ht := card_le_card hs
  rw [card_model ho.pos ho] at ht
  refine ⟨by omega,fun h => by omega,⟨{1,I},_,ho.pos,by simp,card_le_two,?_⟩,?_⟩
  · intro x hx
    rcases mem_insert.mp (hs hx) with rfl|hy
    · exact mem_insert_self ..
    apply mem_insert_of_mem
    rcases mem_union.mp hy with ha|ha
    · exact mem_mul.mpr ⟨1,by simp,x,ha,one_mul _⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_mul.mpr ⟨I,by simp,z,hz,rfl⟩
  simp [h₀,lengths_model ho h₀ hs hm hn]

theorem project_to_form (hc : Conclusions η N) (hg : General P)
    (hn : N ≤ P.card) (hn' : 2000 ≤ P.card) (hq : 5*(lines P).card ≤ 8*P.card)
    (hm : InBand η P.card (lines P).card) :
    ∃ F : PlaneMap, Form (P.image F) (lines P).card := by
  have hp (F : PlaneMap) : (P.image F).card = P.card := card_image_of_injective _ F.injective
  by_cases ht : fits P
  · obtain ⟨F,hF⟩ := ht
    exact ⟨F,regular_form hF (by rwa [hp]) (by rwa [hp])⟩
  obtain ⟨h,hm',hh⟩ := (hc.forms P hn _ hm).mp ⟨hg,rfl,ht⟩
  rw [hm'] at hq ⊢
  rcases hh with ⟨g,F,hu,hd,hs⟩|⟨ho,D,hD,heq⟩
  · exact ⟨F,circular_form hs hu hd (by rwa [hp]) (by rwa [hp])⟩
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp heq
  exact ⟨F,centre_form ho (by rw [hF];exact zero_mem_deletion ho hD)
    (by rw [hF];exact deletion_subset ..) (by rwa [hp]) (by rwa [hp])⟩

theorem uniform_form :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/10 ∧ ∃ N : ℕ, 2000 ≤ N ∧
      ∀ P : Finset ℂ, General P → N ≤ P.card → InBand η P.card (lines P).card →
        ∃ F : PlaneMap, Form (P.image F) (lines P).card := by
  obtain ⟨η,hη,N,hc⟩ := jamison_uniform_classification
  refine ⟨min η (1/10),lt_min hη (by norm_num),min_le_right ..,
    max N 2000,le_max_right ..,?_⟩
  intro P hg hn hm
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have hq : InBand η P.card (lines P).card :=
    hm.trans (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left ..) _) (by positivity))
  have hw := narrow (min_le_right ..) hm
  exact project_to_form hc hg hn hn' hw hq

end Chord

end Directions
