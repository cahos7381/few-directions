module

public import Addenda.Incidence.Trine4Start

/-!
# The continuum, cubic and empty cases for each indicated offset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

open Quartic Spectrum Chord

open Cardinal

def countAt (k j : ℕ) := floorCount (2*k)+j

def groupAt (k d j : ℕ) := classes (2*k+2) d (countAt k j)

theorem tangible (hk : 27500 ≤ k) (hj : j ∈ offsets k) (Q : TripleSet (2*k) Y)
    (he : extra (roots (2*k)) (key Y) = j) :
    Cardinal.mk (groupAt k 3 j) = 𝔠 ∧
    (groupAt k 4 j).Finite ∧ k ≤ (groupAt k 4 j).ncard ∧
    (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ groupAt k 4 j) ∧
    ∀ d ≥ 5, groupAt k d j = ∅ := by
  have hh : 40<2*k := by omega
  have hn : 55002 ≤ 2*k+2 := by omega
  have hm := (Q.model_one hh).2.2.2.2.2.2
  rw [he] at hm
  have hc := variant_classes hh Q.ev hm
  obtain ⟨hl,m,hs,hm'⟩ := (table _ _).mp hj
  have hv := small k hs
  have hx := below hh
  obtain ⟨hf,_,_,ht⟩ := direction_six_transition hn hc
    (by rw [Nat.add_sub_cancel];omega) (by rw [Nat.add_sub_cancel];omega)
  obtain ⟨u,hu,he'⟩ := spread Q.pos Q.ev Q.unit Q.outside
  have hp : code u ∉ roots (2*k) := by rw [he'];exact Q.outside
  obtain ⟨ha,hb⟩ := direction_six_tangents hh Q.ev hu hp
  rw [he',he] at ha
  rw [he',Q.clear,card_empty] at hb
  have hs := Set.ncard_le_ncard ha hf
  rw [Set.ncard_coe_finset] at hs
  exact ⟨hc,hf,by unfold groupAt countAt;omega,direction_six_transfer hn hc,ht⟩

theorem construct (hk : 27500 ≤ k) (hg : 272<(2*k)/(2*k).gcd (2*conductor))
    (hj : j ∈ offsets k) :
    Cardinal.mk (groupAt k 3 j) = 𝔠 ∧
    (groupAt k 4 j).Finite ∧ k ≤ (groupAt k 4 j).ncard ∧
    (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ groupAt k 4 j) ∧
    ∀ d ≥ 5, groupAt k d j = ∅ := by
  obtain ⟨_,m,hm,he⟩ := (table k j).mp hj
  obtain ⟨Q,hc⟩ := example_ok hg hm
  exact tangible hk hj Q (hc.trans he)

theorem full_size (hk : 15*10^17 ≤ k) (hj : j ∈ offsets k) :
    Cardinal.mk (groupAt k 3 j) = 𝔠 ∧
    (groupAt k 4 j).Finite ∧
    (2*k+2)^3 ≤ 100*(groupAt k 4 j).ncard ∧
    (groupAt k 4 j).ncard ≤ 5*10^15*(2*k+2)^3 ∧
    (∃ P, innerPoints P = ∅ ∧ affineClass P ∈ groupAt k 4 j) ∧
    ∀ d ≥ 5, groupAt k d j = ∅ := by
  have hg : 272<(2*k)/(2*k).gcd (2*conductor) := by
    rw [Nat.lt_div_iff_mul_lt' (Nat.gcd_dvd_left ..)]
    have := Nat.le_of_dvd (show 0<2*conductor by decide) (Nat.gcd_dvd_right (2*k) _)
    unfold conductor at this ⊢
    omega
  obtain ⟨hc,hf,_,ht,hn⟩ := construct (by omega) hg hj
  obtain ⟨hl,m,hm,rfl⟩ := (table _ _).mp hj
  obtain ⟨_,hx,hy⟩ := order_three hk hm hl
  exact ⟨hc,hf,hx,hy,ht,hn⟩

end Four

end Trine

end Trace

end Directions
