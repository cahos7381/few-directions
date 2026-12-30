module

public import Addenda.Configurations.SevenExact
public import Addenda.Incidence.TripleFormula

/-!
# The two orders and their overlap
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple
namespace Seven

open Atoms Frequency

variable {φ : Mark → ℂ} {K : ℕ} {i j : Mark} {S T : Finset Mark}


def zone (A : Finset ℂ) (p : ℂ) (k : ℕ) := A.filter fun a => bounded a p k

def narrow : Cut :=
  ⟨fun a p => ¬bounded a p 60 ∧ ¬bounded a p 42, fun h e => h.1 (e.raise (by decide)),
    fun h e => ⟨fun g => h.1 ((bounded_cube (by decide) e).mp g),
                fun g => h.2 ((bounded_cube (by decide) e).mp g)⟩⟩

theorem overlap (A : Finset ℂ) (hp : p ≠ 0) :
    zone A p 60 ∩ zone A p 42 = zone A p 6 := by
  ext x
  simp only [zone,mem_inter,mem_filter]
  constructor
  · rintro ⟨⟨hx,h₁⟩,_,h₂⟩
    have ht {m : ℕ} : (x^2/p)^m = 1 ↔ bounded x p m := by
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hp)];rfl
    exact ⟨hx,ht.mp (orderOf_dvd_iff_pow_eq_one.mp
      (show orderOf (x^2/p) ∣ Nat.gcd 60 42 from
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (ht.mpr h₁)) (orderOf_dvd_of_pow_eq_one (ht.mpr h₂))))⟩
  rintro ⟨hx,hf⟩
  exact ⟨⟨hx,hf.raise (by decide)⟩,hx,hf.raise (by decide)⟩

theorem meet (A B : Finset ℂ) (u : ℂ) :
    remainder A u ∩ remainder B u = remainder (A ∩ B) u := by
  ext X
  simp only [mem_inter,mem_rem,subset_inter_iff]
  tauto

theorem inside (hx : X ∈ remainder A u) (k : ℕ) :
    X ∈ remainder (zone A (code u) k) u ↔ small X (code u) k := by
  obtain ⟨hs,ht⟩ := mem_rem.mp hx
  exact ⟨fun h _ he => (mem_filter.mp ((mem_rem.mp h).1 he)).2,
    fun h => mem_rem.mpr ⟨fun _ he => mem_filter.mpr ⟨hs he,h _ he⟩,ht⟩⟩

end Seven
end Triple

end Trace

end Directions
