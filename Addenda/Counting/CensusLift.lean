module

public import Addenda.Configurations.Erased

/-!
# Every primitive value of an eligible order has two vertex lifts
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

def ofOrder (h : ℕ) (p : ℂ) (e : ℕ) := (roots h).filter fun t => scale p t = e

theorem minus (hh : 0 < h) (hv : Even h) (he : Eligible h e) (hx : x ∈ roots h)
    (ho : orderOf x = e) : x^(h/2) = -1 := by
  have h₂ : (x^(h/2))^2 = (1:ℂ)^2 := by
    rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp hv),one_pow]
    exact (mem_roots hh).mp hx
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp h₂).resolve_left ?_
  intro h₁
  have hd := orderOf_dvd_of_pow_eq_one h₁
  rw [ho,Nat.dvd_div_iff_mul_dvd (even_iff_two_dvd.mp hv),mul_comm,
    ←Nat.dvd_div_iff_mul_dvd he.2.1] at hd
  exact Nat.not_even_iff_odd.mpr he.2.2 (even_iff_two_dvd.mpr hd)

theorem lift (g : Grid O (roots h) u h) (he : Eligible h e) (hx : x ∈ roots h)
    (ho : orderOf x = e) : ∃ t ∈ roots h, t^2 / code u = x := by
  have hh := g.pos
  have ht := Nat.mul_div_cancel' (even_iff_two_dvd.mp g.even)
  have hn : 0 < h/2 := by have := Nat.even_iff.mp g.even;omega
  have hp : (code u)^(h/2) = -1 := by
    apply half_axis hn
    · rw [ht];exact g.old
    rw [ht];exact fun _ hz => g.pair.axis_ne hz
  have h₁ : (x*code u)^(h/2) = 1 := by
    rw [mul_pow,hp,minus hh g.even he hx ho,neg_mul_neg,one_mul]
  obtain ⟨t,ht',hs⟩ := square_root hn h₁
  rw [ht] at ht'
  exact ⟨t,ht',(div_eq_iff g.code_nz).mpr hs⟩

theorem two (g : Grid O (roots h) u h) (he : Eligible h e) (hx : x ∈ roots h)
    (ho : orderOf x = e) :
    ((ofOrder h (code u) e).filter (fun t => t^2 / code u = x)).card = 2 := by
  obtain ⟨t,ht,hp⟩ := lift g he hx ho
  have hh : (ofOrder h (code u) e).filter (fun t => t^2 / code u = x) = {t,-t} := by
    ext y
    rw [mem_filter,ofOrder,mem_filter,scale,mem_insert,mem_singleton]
    have eq : y^2/code u = x ↔ y = t ∨ y = -t := by
      rw [←hp,div_left_inj₀ g.code_nz,sq_eq_sq_iff_eq_or_eq_neg]
    refine ⟨fun h => eq.mp h.2,fun h => ⟨⟨?_,by rw [eq.mpr h,ho]⟩,eq.mpr h⟩⟩
    rcases h with rfl|rfl
    · exact ht
    exact Moving.neg_root g.pos g.even ht
  rw [hh,Twin.pair_card (g.pair.unit _ ht)]


theorem weight (g : Grid O (roots h) u h) (he : Eligible h e) :
    (ofOrder h (code u) e).card = 2*e.totient := by
  have hf : Set.MapsTo (fun t => t^2/code u) ↑(ofOrder h (code u) e)
      ↑((roots h).filter (fun c => orderOf c = e)) := by
    intro t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨?_,hs⟩
    change t^2/code u ∈ roots h
    rw [pow_two,div_eq_mul_inv]
    exact mul_mem_roots g.pos (mul_mem_roots g.pos ht ht) (inv_mem_roots g.pos g.old)
  rw [card_eq_sum_card_fiberwise hf,
    sum_congr rfl (fun _ hx => two g he (mem_filter.mp hx).1 (mem_filter.mp hx).2),
    sum_const,roots_of_order g.pos he.2.1,smul_eq_mul,mul_comm]

end Census
end Deletion
end Triple

end Trace

end Directions
