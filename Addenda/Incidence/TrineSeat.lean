module

public import Addenda.Incidence.TrineSix

/-!
# A contact model for each triple, with at least six extra conics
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

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}

open Quartic Spectrum Chord

def square (h : ℕ) (Y : Finset ℂ) := ∃ w ∈ roots h, w^2 = -productOf Y

theorem spread (hh : 0 < h) (hv : Even h) (hu : ‖p‖=1) (hp : p ∉ roots h) :
    ∃ u, u ≠ 0 ∧ code u=p := by
  have hn : (1:ℂ)+p ≠ 0 := by
    intro he
    apply hp
    rw [eq_neg_of_add_eq_zero_right he]
    exact Moving.neg_root hh hv (one_mem_roots hh)
  refine ⟨1+p,hn,?_⟩
  rw [code,div_eq_iff (by rw [Ne,map_eq_zero_iff _ (starRingEnd ℂ).injective];exact hn : conj (1+p) ≠ 0),map_add,map_one,mul_add,mul_one,
    unit_conj hu,add_comm]

namespace TripleSet
variable (Q : TripleSet h Y)
include Q

theorem model_one (hh : 40 < h) :
    atOne (key Y) ≠ 0 ∧ Touch (atOne (key Y)) 1 ∧ ‖atOne (key Y)‖ ≠ 1 ∧
    code (atOne (key Y)) = key Y ∧
    seat h (key Y) ∈ classes (h+2) 4 (floorCount h + extra (roots h) (key Y)) ∧
    extra (roots h) (key Y) = (Triple.tests (roots h) (key Y)).card ∧
    floorCount h + extra (roots h) (key Y) ∈ variants h := by
  obtain ⟨u,hu,he⟩ := spread Q.pos Q.ev Q.unit Q.outside
  have hp : code u ∉ roots h := by rw [he];exact Q.outside
  have ht : (1:ℂ) ∈ available h u := by
    rw [available,he,Q.clear,sdiff_empty]
    exact one_mem_roots Q.pos
  have a := general hh Q.ev hu hp ht
  obtain ⟨hc,hd,hq⟩ := tangent Q.pos Q.ev hu hp (one_mem_roots Q.pos)
  have h₁ := build hh Q.ev hu hp ht
  have h₂ := (Spectrum.excess a (by rwa [hc])).1
  have h₃ := Spectrum.listed a (by rwa [hc])
  rw [Spectrum.full a,hc] at h₃
  rw [hc] at h₂
  have hz := norm_pos_iff.mp (zero_lt_one.trans hq)
  have ha : atOne (key Y) = point u 1 := by rw [←he,←hc,place hz hd]
  rw [seat,ha,←he]
  exact ⟨hz,hd,hq.ne',hc,h₁,h₂,h₃⟩

theorem extras (hh : 40 < h) (he : square h Y) : 6 ≤ extra (roots h) (key Y) := by
  obtain ⟨w,hm,hw⟩ := he
  rw [(Q.model_one hh).2.2.2.2.2.1]
  exact Q.six hm hw

end TripleSet

end Trine

end Trace

end Directions
