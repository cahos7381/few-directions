module

public import Lift30.Background.Rigidity.ShellProjectionGraph

/-!
# An elementary bound for a graph determining few slopes over a finite field
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
open Multiplicative
variable {G : Type*} [AddCommGroup G] {A B : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ} {C : Set (Grid r)} {D : Set (Space r p)}
variable {K : Type*} [Field K] [DecidableEq K] {S : Finset K} {f : K → K}

def secant (f : K → K) (b x : K) := (f b-f x)/(x-b)
def limited (f : K → K) (S : Finset K) :=
  ∀ x y d, x≠y → f x+d*x=f y+d*y → d∈S

omit [DecidableEq K] in
theorem secant_eq {x b : K} (h : x≠b) (d : K) :
    secant f b x=d ↔ f x+d*x=f b+d*b := by
  rw [secant,div_eq_iff (sub_ne_zero.mpr h)]
  constructor <;> intro hv <;> linear_combination -hv

omit [DecidableEq K] in
theorem limited.mem (h : limited f S) {x b : K} (hn : x≠b) : secant f b x∈S :=
  h x b _ hn ((secant_eq hn _).mp rfl)

omit [DecidableEq K] in
theorem equal_slopes {x y d e : K} (hd : f x+d*x=f y+d*y)
    (he : f x+e*x=f y+e*y) (hn : e≠d) : x=y := by
  apply sub_eq_zero.mp
  apply (mul_left_cancel₀ (sub_ne_zero.mpr hn))
  linear_combination he-hd

theorem limited.fiber (h : limited f S) {b d : K} (hd : d∈S) (A : Finset K)
    (hv : ∀ x∈A, f x+d*x=f 0) (hb : f b+d*b≠f 0) :
    A.card≤S.card-1 := by
  have ht {x} (hx : x∈A) : x≠b := fun he => hb (he ▸ hv x hx)
  have hn {x} (hx : x∈A) : secant f b x≠d :=
    fun he => hb (((secant_eq (ht hx) d).mp he).symm.trans (hv x hx))
  rw [←card_erase_of_mem hd]
  apply card_le_card_of_injOn (secant f b)
  · intro x hx
    exact mem_erase.mpr ⟨hn hx,h.mem (ht hx)⟩
  intro x hx y hy he
  have hx' := (secant_eq (ht hx) _).mp (rfl : secant f b x=secant f b x)
  have hy' := (secant_eq (ht hy) _).mp he.symm
  exact equal_slopes ((hv _ hx).trans (hv _ hy).symm) (hx'.trans hy'.symm) (hn hx)

theorem limited.line [Fintype K] (h : limited f S)
    (hc : (S.card-2)*S.card<Fintype.card K-1) :
    ∃ d∈S, ∀ x, f x+d*x=f 0 := by
  by_contra! hh
  let U := (univ : Finset K).erase 0
  have hm (x) (hx : x∈U) : secant f 0 x∈S := h.mem (mem_erase.mp hx).1
  have hv (d) (hd : d∈S) : (U.filter (fun x => secant f 0 x=d)).card≤S.card-2 := by
    obtain ⟨b,hb⟩ := hh d hd
    let F := U.filter (fun x => secant f 0 x=d)
    have he (x) (hx : x∈insert 0 F) : f x+d*x=f 0 := by
      rcases mem_insert.mp hx with rfl|hx
      · simp
      have ht := mem_filter.mp hx
      simpa using (secant_eq (mem_erase.mp ht.1).1 d).mp ht.2
    have hb' := h.fiber hd _ he hb
    rw [card_insert_of_notMem (by simp [F,U] : (0:K)∉F)] at hb'
    change F.card≤_
    omega
  have ht := card_le_mul_card_image_of_maps_to hm _ hv
  rw [show U=univ.erase (0:K) by rfl,card_erase_of_mem (mem_univ _),card_univ] at ht
  exact hc.not_ge ht

end Shell.Flow

end Directions
