/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedExtend
public import Lift30.Thresholds.FixedRational
/-!
# The extremal affine classes under a field or degree constraint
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

def extremal (Q : Finset ℂ → Prop) (q t : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ P : Finset ℂ, P.card=q*t ∧ General P ∧ Q P ∧ (lines P).card+t≤2*P.card ∧
    affineClass P=C}

def framed (d : ℕ) (P : Finset ℂ) : Prop :=
  ∃ K : IntermediateField ℚ ℝ, ∃ _ : FiniteDimensional ℚ K, Module.finrank ℚ K≤d ∧ Over K P

theorem Realizes.extremal {Q : Finset ℂ → Prop} (h : Realizes K T g t)
    (hq : 0<q) (hQ : ∀ P : Finset ℂ, (∀ z∈P, PointOver K z) → Q P) :
    affineClass (layers g t q)∈extremal Q q t := by
  obtain ⟨⟨hp,hg,_,_,hc⟩,hm⟩ := h.2 q hq
  refine ⟨_,hc,hg,hQ _ hp,?_,affineClass_image T _⟩
  rw [hc,hm,Nat.sub_mul,one_mul,mul_assoc]
  have := Nat.le_mul_of_pos_left t hq
  omega

theorem Peak.width_eq {p : ℕ} (h : Peak P K q t F) (hc : P.card=p*t) :
    q=p :=
  Nat.eq_of_mul_eq_mul_right (by have := h.largest.six;omega : 0<t) (h.size.symm.trans hc)

theorem Five.fixed_classes (h : Five) :
    ∃ N : ℕ, ∀ K : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ K],
      ∀ q t : ℕ, t=periodBound K → 0<q → N≤q*t → ∀ C,
      C∈extremal (Over K) q t ↔ ∃ g, UnitStep K t g ∧ affineClass (layers g t q)=C := by
  obtain ⟨N,hN⟩ := h.fixed_peak
  refine ⟨N,?_⟩
  intro K hK q t ht hq hn C
  subst t
  constructor
  · rintro ⟨P,hc,hg,hp,hm,rfl⟩
    obtain ⟨p,F,hh⟩ := hN P hg (by omega) K hp hm
    have e := hh.width_eq hc
    subst p
    obtain ⟨T,g,ha,he⟩ := hh.chain hp
    exact ⟨g,ha,by rw [he,chain,affineClass_image]⟩
  rintro ⟨g,hg,rfl⟩
  obtain ⟨T,hT⟩ := hg.realize (largest_period K)
  exact hT.extremal hq (fun _ hp => of_coordinates hp)

theorem Five.bounded_classes (h : Five) :
    ∃ N : ℕ, ∀ d q t : ℕ, 0<d → t=cap d → 0<q → N≤q*t → ∀ C,
      C∈extremal (framed d) q t ↔ ∃ g, Parameter t g ∧ affineClass (layers g t q)=C := by
  obtain ⟨N,hN⟩ := h.bounded_peak
  refine ⟨N,?_⟩
  intro d q t hd ht hq hn C
  subst t
  constructor
  · rintro ⟨P,hc,hg,⟨K,hK,hk,hp⟩,hm,rfl⟩
    obtain ⟨hφ,p,F,hh⟩ := hN P hg (by omega) K hp d hk hm
    have e := hh.width_eq hc
    subst p
    obtain ⟨T,g,ha,he⟩ := hh.chain hp
    exact ⟨g,ha.parameter hh.largest.admissible hφ,by rw [he,chain,affineClass_image]⟩
  rintro ⟨g,hg,rfl⟩
  obtain ⟨K,hK,hk,hb⟩ := cap_field hd
  have ha := periodBound_admissible K
  rw [hb] at ha
  obtain ⟨T,hT⟩ := hg.realize (by have := six_le_cap hd;omega) (cap_even hd) ha
  exact hT.extremal hq (fun _ hp => ⟨K,hK,hk,of_coordinates hp⟩)

theorem Five.bounded_extend (h : Five) :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N≤P.card →
      ∀ K : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ K], (∀ z∈P, PointOver K z) →
      ∀ d, Module.finrank ℚ K≤d → (lines P).card+cap d≤2*P.card →
      2*Module.finrank ℚ K=(cap d).totient ∧
      (∀ w : ℂ, IsPrimitiveRoot w (cap d) → K=realCyclo w) ∧
      ∃ q T g, Parameter (cap d) g ∧ P=chain T g (cap d) q ∧ Realizes K T g (cap d) := by
  obtain ⟨N,hN⟩ := h.bounded_peak
  refine ⟨N,?_⟩
  intro P hg hn K hK hp d hk hm
  obtain ⟨hφ,q,F,hh⟩ := hN P hg hn K (of_coordinates hp) d hk hm
  obtain ⟨T,g,ha,he,hr⟩ := hh.extend hp
  exact ⟨hφ,fun _ hw => trace_degree_eq hh.largest.admissible hφ hw,q,T,g,
    ha.parameter hh.largest.admissible hφ,he,hr⟩

end Directions.BandGap.Lift.Drop

