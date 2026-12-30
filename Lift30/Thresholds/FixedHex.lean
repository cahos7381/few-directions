/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedClasses
/-!
# All affine classes attaining the sharp lattice saving
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

open Turn.Petals

theorem clear_rational (A : Finset ℝ) (h : ∀ x∈A, x∈(⊥ : IntermediateField ℚ ℝ)) :
    ∃ D : ℕ, 0<D ∧ ∀ x∈A, ∃ a : ℤ, (D:ℝ)*x=a := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert z A hz ih =>
    obtain ⟨D,hD,hc⟩ := ih (fun _ hx => h _ (mem_insert_of_mem hx))
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp (h _ (mem_insert_self z A))
    have h₁ : (r.den:ℝ)*z = r.num := by
      rw [←hr]
      change (r.den:ℝ)*(r:ℝ)=r.num
      exact_mod_cast r.den_mul_eq_num
    refine ⟨D*r.den,Nat.mul_pos hD r.den_pos,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨D*r.num,by push_cast;rw [mul_assoc,h₁]⟩
    obtain ⟨a,ha⟩ := hc x hx
    exact ⟨r.den*a,by push_cast;rw [mul_comm (D:ℝ),mul_assoc,ha]⟩

theorem clear_points (hp : ∀ z∈P, PointOver ⊥ z) :
    ∃ T : PlaneMap, IntegerPoints (P.image T) := by
  let A := P.image Complex.re ∪ P.image Complex.im
  have ha : ∀ x∈A, x∈(⊥ : IntermediateField ℚ ℝ) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (hp z hz).1
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (hp z hz).2
  obtain ⟨D,hD,hc⟩ := clear_rational A ha
  let T := changeAxes D 0 0 D 0 0 (by rw [zero_mul,sub_zero];positivity)
  refine ⟨T,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨a,ha⟩ := hc _ (mem_union_left _ (mem_image_of_mem Complex.re hy))
  obtain ⟨b,hb⟩ := hc _ (mem_union_right _ (mem_image_of_mem Complex.im hy))
  exact ⟨⟨a,by simpa [T] using ha⟩,⟨b,by simpa [T] using hb⟩⟩

theorem rational_period : periodBound (⊥ : IntermediateField ℚ ℝ)=6 := by
  apply le_antisymm _ (largest_period _).six
  rw [←cap_one]
  exact periodBound_le_cap (by rw [IntermediateField.finrank_bot])

theorem Five.lattice_classes (h : Five) :
    ∃ N : ℕ, ∀ q, 0<q → N≤q*6 → ∀ C,
      C∈extremal IntegerPoints q 6 ↔ ∃ g, Parameter 6 g ∧ affineClass (layers g 6 q)=C := by
  obtain ⟨N,hN⟩ := h.bounded_classes
  refine ⟨N,?_⟩
  intro q hq hn C
  constructor
  · rintro ⟨P,hc,hg,hp,hm,hC⟩
    exact (hN 1 q 6 (by decide) cap_one.symm hq hn C).mp
      ⟨P,hc,hg,⟨⊥,inferInstance,by rw [IntermediateField.finrank_bot],hp.over⟩,hm,hC⟩
  rintro ⟨g,hg,rfl⟩
  obtain ⟨T,hT⟩ := hg.realize (by decide) (by decide) (six_admissible ⊥)
  obtain ⟨⟨hp,hg,_,_,hc⟩,hm⟩ := hT.2 q hq
  obtain ⟨U,hu⟩ := clear_points hp
  refine ⟨_,by rw [card_image_of_injective _ U.injective,hc],hg.image_affine U,hu,?_,?_⟩
  · rw [card_lines_affine,card_image_of_injective _ U.injective,hm,hc]
    omega
  rw [affineClass_image,chain,affineClass_image]

theorem Five.hexagons (h : Five) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N≤P.card → RationalFrame P →
      (lines P).card+5≤2*P.card →
      ∃ q T g, P.card=q*6 ∧ (lines P).card+6=2*P.card ∧ Parameter 6 g ∧
        P=chain T g 6 q := by
  obtain ⟨N,hN⟩ := h.fixed_peak
  obtain ⟨M,hM⟩ := h.rational_counts
  refine ⟨max N M,?_⟩
  intro P hg hn hp hm
  have hf : FrameCount ⊥ P.card (lines P).card := ⟨P,rfl,no_three_iff.mpr hg,hp,card_slopes P⟩
  have he := (hM P.card _ (by omega)).1.mp hf
  unfold RationalSpectrum at he
  have hh : (lines P).card+periodBound (⊥ : IntermediateField ℚ ℝ) ≤ 2*P.card := by
    rw [rational_period]
    omega
  obtain ⟨q,F,hs⟩ := hN P hg (by omega) ⊥ hp hh
  rw [rational_period] at hs
  obtain ⟨T,g,ha,hg⟩ := hs.chain hp
  exact ⟨q,T,g,hs.size,hs.saving,ha.parameter hs.largest.admissible
    (by rw [IntermediateField.finrank_bot];decide),hg⟩

end Directions.BandGap.Lift.Drop
