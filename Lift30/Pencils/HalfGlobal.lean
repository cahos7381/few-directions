/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfTwins
public import Lift30.CapLinear
public import Lift30.Incidence.ArbitraryPole

/-!
# Half-integer direction bounds for bounded collinearity
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound Literal

variable {P A : Finset ℂ} {D B h : ℕ}

namespace HalfFan

/-- The full collection of D nonzero classes on a single regular layer. -/
structure Single (P A : Finset ℂ) (D h : ℕ) : Prop extends Circular P A D where
  pos : 0<h
  layer : OneLayer A h
  even : A.card+D+1 ≤ P.card → Even h
  price : h+D*A.card+14*D ≤ (codes P).card+28*D^2

/-- A double layer consists of two rotated copies of the same polygon.
A torsion ratio of their phases permits a sharper bound. -/
structure Double (P A : Finset ℂ) (D h : ℕ) (z : ℂ) : Prop extends Circular P A D where
  pos : 0<h
  layer : TwoLayers A h z
  price : 3*h+D*A.card+38*D ≤ (codes P).card+112*D^2
  gap : (2*D+3)*P.card + 68*D ≤ 2*(codes P).card + 228*D^2 + 3
  torsion : ∀ k : ℕ, 0<k → z^k=1 →
    (2*D+3)*P.card + 20*D ≤ 2*(codes P).card + 60*D^2 + 3

theorem Single.shape (s : Single P A 1 h) : ∃ p, Wheel.Shape P A h p := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (((P\A).erase 0).image symmetry).card by rw [s.count];decide)
  obtain ⟨p,hp,_⟩ := mem_image.mp hz
  exact ⟨p,s.core,s.pos,s.layer,hp,by intro he;exact s.even (by omega)⟩

theorem Fewer.zero (f : Fewer P 1) :
    ∃ (F : PlaneMap) (q : ℂ → Prop), Standard q ∧ ∀ z∈P, F z=0 ∨ q (F z) := by
  obtain ⟨F,q,A,g⟩ := f
  refine ⟨F,q,g.standard,?_⟩
  intro z hz
  by_cases h : F z=0
  · exact Or.inl h
  by_cases ha : F z∈A
  · exact Or.inr (g.onCurve _ ha)
  have hp : F z ∈ ((P.image F)\A).erase 0 :=
    mem_erase.mpr ⟨h,mem_sdiff.mpr ⟨mem_image_of_mem _ hz,ha⟩⟩
  have he := card_pos.mpr (show ((((P.image F)\A).erase 0).image symmetry).Nonempty from
    ⟨_,mem_image_of_mem _ hp⟩)
  have := g.count
  omega

end HalfFan

open HalfFan

theorem ArbitraryChief.half_layers (ha : ArbitraryChief P (D+2)) (hd : 1 ≤ D)
    (hn : 9000000*(8*D)^7 ≤ P.card) (hm : 2*(lines P).card ≤ (2*D+3)*P.card) :
    Fewer P D ∨ ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ),
      Single (P.image F) A D h ∨ ∃ z, Double (P.image F) A D h z := by
  rcases ha.half hd hn hm with he|⟨F,A,h,hh,c,hc|⟨z,hc⟩⟩
  · exact Or.inl he
  · refine Or.inr ⟨F,A,h,Or.inl ⟨c,hh,hc,?_,c.single hh hc⟩⟩
    exact c.even hh hc (by rwa [card_image_of_injective _ F.injective]) hd
      (by rwa [card_codes_affine,← card_lines,card_image_of_injective _ F.injective])
  exact Or.inr ⟨F,A,h,Or.inr ⟨z,c,hh,hc,c.double hh hc,c.double_gap hh hc,
    fun _ hk hz => c.double_torsion_gap hh hc hk hz⟩⟩

theorem bounded_half_layers (D B : ℕ) (hd : 1≤D) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      2*(slopes P).card ≤ (2*D+3)*P.card →
      Fewer P D ∨ ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ),
        Single (P.image F) A D h ∨ ∃ z, Double (P.image F) A D h z := by
  obtain ⟨N,hN⟩ := bounded_chief (D+2) B (by omega)
  refine ⟨N+9000000*(8*D)^7,?_⟩
  intro P hb hn hm
  rw [card_slopes] at hm
  have hl : (lines P).card ≤ (D+2)*P.card := by linarith only [hm,Nat.zero_le P.card]
  exact (hN P hb (by omega) hl).half_layers hd (by omega) hm

/-- An absolute gap below the next half-integer leaves only a single
layer whenever all D nonzero antipodal classes occur. -/
theorem bounded_half_single (D B : ℕ) (hd : 1≤D) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      2*(slopes P).card+228*D^2+3 < (2*D+3)*P.card+68*D →
      Fewer P D ∨ ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ), Single (P.image F) A D h := by
  obtain ⟨N,hN⟩ := bounded_half_layers D B hd
  refine ⟨N,?_⟩
  intro P hb hn hm
  have hD := Nat.le_self_pow (by decide : (2:ℕ)≠0) D
  rcases hN P hb hn (by omega) with he|⟨F,A,h,s|⟨_,s⟩⟩
  · exact Or.inl he
  · exact Or.inr ⟨F,A,h,s⟩
  have := s.gap
  rw [card_codes_affine,←card_lines,←card_slopes,card_image_of_injective _ F.injective] at this
  omega

/-- At most one nonzero antipodal pair of exceptions. Either the set
lies on a standard conic with the origin allowed, or the conic is a
regular polygon layer and the exceptional pair is explicit. -/
theorem bounded_five_halves (B : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      2*(slopes P).card+164 ≤ 5*P.card →
      (∃ (F : PlaneMap) (q : ℂ → Prop), Standard q ∧ ∀ z∈P, F z=0 ∨ q (F z)) ∨
      ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ) (p : ℂ),
        Wheel.Shape (P.image F) A h p ∧ h+A.card ≤ (slopes P).card+14 := by
  obtain ⟨N,hN⟩ := bounded_half_single 1 B le_rfl
  refine ⟨N,?_⟩
  intro P hb hn hm
  rcases hN P hb hn (by omega) with f|⟨F,A,h,s⟩
  · exact Or.inl f.zero
  obtain ⟨p,g⟩ := s.shape
  refine Or.inr ⟨F,A,h,p,g,?_⟩
  have ht := s.price
  rw [card_codes_affine,←card_lines,←card_slopes] at ht
  omega

end Directions.BandGap.Lift

