module

public import Addenda.Counting.CensusLift

/-!
# Multiplicity of a prescribed six-point count among marked vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

namespace Census
variable {r s l' : ℕ} {P Q : Finset ℂ} {D : Set (Finset ℂ)}

def orders (h m : ℕ) := h.divisors.filter fun e => Odd (h/e) ∧ result h e = m

def mass (h m : ℕ) := ∑ e ∈ orders h m, e.totient

def fiber (h : ℕ) (u : ℂ) (m : ℕ) :=
  (roots h).filter fun x => count (puncture h u x) 6 = m

theorem mem_orders (hh : 0 < h) : e ∈ orders h m ↔ Eligible h e ∧ result h e = m := by
  rw [orders,mem_filter,Nat.mem_divisors]
  exact ⟨fun ⟨⟨hd,_⟩,ho,he⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hh,hd,ho⟩,he⟩,
    fun ⟨⟨_,hd,ho⟩,he⟩ => ⟨⟨hd,hh.ne'⟩,ho,he⟩⟩

theorem vertex_count (hv : Twin.Valid h u) (hh : 8 ≤ h) (m : ℕ) :
    (fiber h u m).card = 2*mass h m := by
  have g := grid hv hh
  have hf : Set.MapsTo (scale (code u)) ↑(fiber h u m) ↑(orders h m) := by
    intro t ht
    obtain ⟨ht,hl⟩ := mem_filter.mp ht
    exact (mem_orders hv.pos).mpr ⟨possible g ht, (model hv hh ht).2.2.2.2.2.2.symm.trans hl⟩
  rw [card_eq_sum_card_fiberwise hf,mass,mul_sum]
  refine sum_congr rfl ?_
  intro e he
  obtain ⟨hk,hr⟩ := (mem_orders hv.pos).mp he
  rw [←weight g hk]
  congr 1
  ext t
  rw [mem_filter,fiber,mem_filter,ofOrder,mem_filter]
  refine ⟨fun ⟨⟨ht,_⟩,hs⟩ => ⟨ht,hs⟩,fun ⟨ht,hs⟩ => ⟨⟨ht,?_⟩,hs⟩⟩
  rw [(model hv hh ht).2.2.2.2.2.2,hs,hr]


def bump (h m : ℕ) := if h%4=2 ∧ result h 2=m then 1 else 0

theorem special (hv : Twin.Valid h u) (hh : 8 ≤ h) (hx : x ∈ roots h)
    (hs : x^2 = -code u) : count (puncture h u x) 6 = result h 2 := by
  have g := grid hv hh
  have he : scale (code u) x = 2 := (fixed g hx).mpr
    ((mate_eq (g.nz hx)).mpr ((pow_two x).symm.trans hs)).symm
  rw [(model hv hh hx).2.2.2.2.2.2,he]

theorem perp (a : Twin.Admissible h r) (hh : 8 ≤ h) (m : ℕ) :
    ((fiber h (Twin.pole h r) m).filter (fun y => y^2 = -code (Twin.pole h r))).card =
      2*bump h m := by
  by_cases hs : result h 2 = m
  · have eq : (fiber h (Twin.pole h r) m).filter (fun y => y^2 = -code (Twin.pole h r))
        = (roots h).filter (fun y => y^2 = -code (Twin.pole h r)) := by
      ext t
      rw [mem_filter,fiber,mem_filter,mem_filter]
      exact ⟨fun ⟨⟨ht,_⟩,he⟩ => ⟨ht,he⟩,
        fun ⟨ht,he⟩ => ⟨⟨ht,(special a.valid hh ht he).trans hs⟩,he⟩⟩
    rw [eq,a.perp_count]
    simp [bump,hs]
  have eq : (fiber h (Twin.pole h r) m).filter (fun y => y^2 = -code (Twin.pole h r)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact hs ((special a.valid hh hx he).symm.trans hl)
  simp [eq,bump,hs]

end Census
end Deletion
end Triple

end Trace

end Directions
