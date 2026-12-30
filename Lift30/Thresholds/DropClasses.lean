/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropSeven
public import Lift30.Thresholds.DropStack
/-!
# Optimal affine classes and extension without moving any old point
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Turn.Petals
variable {p q r t : ℕ} {g g' : ℂ} {K : IntermediateField ℚ ℝ}
    {T : PlaneMap} {P : Finset ℂ} {C D : Set (Finset ℂ)}

/-- No geometric restriction beyond general position occurs in this definition. -/
def optimalClasses (p t : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ K),
    P.card=p*t ∧ General P ∧ (∀ z∈P, PointOver K z) ∧ (lines P).card ≤ (2*p-1)*t ∧
      Module.finrank ℚ K = degree (p*t) ((2*p-1)*t) ∧ affineClass P = C}

def linked (p q t : ℕ) (C D : Set (Finset ℂ)) : Prop :=
  ∃ g, Parameter t g ∧ affineClass (layers g t p)=C ∧ affineClass (layers g t q)=D

theorem linked.symm (h : linked p q t C D) : linked q p t D C := by
  obtain ⟨g,hg,hc,hd⟩ := h
  exact ⟨g,hg,hd,hc⟩

theorem linked.unique {D' : Set (Finset ℂ)} (h : linked p q t C D)
    (h' : linked p q t C D') (ht : 3 ≤ t) (he : Even t) (hp : 2≤p) (hq : 2≤q) : D=D' := by
  obtain ⟨g,hg,hc,hd⟩ := h
  obtain ⟨g',hg',hc',hd'⟩ := h'
  rw [←hd,←hd']
  exact ((hg.stack ht he hq).equiv (hg'.stack ht he hq)).mpr
    (((hg.stack ht he hp).equiv (hg'.stack ht he hp)).mp (hc.trans hc'.symm))

theorem Realizes.optimal (hr : Realizes K T g t) (hp : 0<p)
    (hm : Minimum p t (Module.finrank ℚ K)) [FiniteDimensional ℚ K] :
    affineClass (layers g t p) ∈ optimalClasses p t := by
  obtain ⟨⟨hc,hg,_,_,hn⟩,hd⟩ := hr.2 p hp
  exact ⟨_,K,inferInstance,hn,hg,hc,hd.le,hm.degree_eq.symm,affineClass_image T _⟩

theorem Seven.classes (h : Seven) :
    ∃ N : ℕ, ∀ p t : ℕ, 2≤p → 7≤t → N ≤ p*t → Even t → Isolated p t →
      ∀ C, C ∈ optimalClasses p t ↔ ∃ g, Parameter t g ∧ affineClass (layers g t p) = C := by
  obtain ⟨N,hN⟩ := h.isolated
  refine ⟨N,?_⟩
  intro p t hp ht hn he hi C
  obtain ⟨hm,hf⟩ := hN p t (by omega) ht hn he hi
  constructor
  · rintro ⟨P,K,hK,hc,hg,hz,hd,hφ,rfl⟩
    rw [hm.degree_eq] at hφ
    obtain ⟨_,hh⟩ := hf P K hg (of_coordinates hz) hc hd (by omega)
    obtain ⟨T,g,ha,hP,_⟩ := hh.extend hz hp
    exact ⟨g,ha,by rw [hP,chain,affineClass_image]⟩
  rintro ⟨g,hg,rfl⟩
  have hw := Complex.isPrimitiveRoot_exp t (by omega)
  obtain ⟨hK,hφ⟩ := realCyclo_degree (by omega) hw
  obtain ⟨T,hr⟩ := hg.canonical (by omega) he hw
  rw [←hφ,Nat.mul_div_cancel_left _ (by decide : 0<2)] at hm
  exact hr.optimal (by omega) hm

theorem Seven.correspondence (h : Seven) :
    ∃ N : ℕ, ∀ p q t : ℕ, 2≤p → 2≤q → 7≤t → N ≤ p*t → N ≤ q*t → Even t →
      Isolated p t → Isolated q t → ∀ C ∈ optimalClasses p t,
        ∃! D, D ∈ optimalClasses q t ∧ linked p q t C D := by
  obtain ⟨N,hN⟩ := h.classes
  refine ⟨N,?_⟩
  intro p q t hp hq ht hn hn' he hi hi' C hC
  obtain ⟨g,hg,rfl⟩ := (hN p t hp ht hn he hi C).mp hC
  have hl : linked p q t (affineClass (layers g t p)) (affineClass (layers g t q)) :=
    ⟨g,hg,rfl,rfl⟩
  exact ⟨_,⟨(hN q t hq ht hn' he hi' _).mpr ⟨g,hg,rfl⟩,hl⟩,
    fun D hd => hd.2.unique hl (by omega) he hp hq⟩

theorem Seven.extend (h : Seven) :
    ∃ N : ℕ, ∀ p t : ℕ, 2≤p → 7≤t → N ≤ p*t → Even t → Isolated p t →
      ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      P.card=p*t → General P → (∀ z∈P, PointOver K z) → (lines P).card ≤ (2*p-1)*t →
      Module.finrank ℚ K = degree (p*t) ((2*p-1)*t) →
      ∃ T g, Parameter t g ∧ P = chain T g t p ∧ Realizes K T g t ∧
        (∀ w : ℂ, IsPrimitiveRoot w t → K=realCyclo w) ∧
        ∀ q : ℕ, 0<q → N ≤ q*t → Isolated q t →
          Minimum q t (Module.finrank ℚ K) ∧
          affineClass (chain T g t q) ∈ optimalClasses q t := by
  obtain ⟨N,hN⟩ := h.isolated
  refine ⟨N,?_⟩
  intro p t hp ht hn he hi P K hK hc hg hz hd hφ
  obtain ⟨hm,hf⟩ := hN p t (by omega) ht hn he hi
  rw [hm.degree_eq] at hφ
  obtain ⟨_,hh⟩ := hf P K hg (of_coordinates hz) hc hd (by omega)
  obtain ⟨T,g,ha,hP,hr,hw⟩ := hh.extend hz hp
  refine ⟨T,g,ha,hP,hr,hw,?_⟩
  intro q hq hn' hi'
  have hm' := (hN q t hq ht hn' he hi').1
  rw [←hφ] at hm'
  exact ⟨hm',by rw [chain,affineClass_image];exact hr.optimal hq hm'⟩

end Directions.BandGap.Lift.Drop
