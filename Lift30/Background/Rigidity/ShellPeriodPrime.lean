module

public import Lift30.Background.Rigidity.ShellPeriodFaces

/-!
# Any tile of prime cardinality has prime multiples of its points as periods
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B T V : Finset G}
  {x y z a b c : G} {n k l p i j N r : ℕ}
variable {f g : FieldFn G}
variable {u v : FieldFn G} {C : Set (Grid r)}
omit [DecidableEq G] in
theorem prime_period (h : Perfect T f) (hp : p.Prime) (hc : T.card=p) (x : G) (ha : a∈T) :
    f (x/a^p)=f x := by
  have hv := prime_scan T 1 hp f x
  have he := scan_power T 1 (p-1) f h.eqn
  rw [Nat.sub_add_cancel hp.one_le,hc] at he
  rw [one_mul,he,Int.modEq_iff_dvd] at hv
  have ht := dvd_pow (dvd_refl (p:ℤ)) (show p-1≠0 by have := hp.one_lt;omega)
  have hd := (dvd_sub_left ht).mp hv
  have hl := h.bound T p x
  have hh := flat T p f x h.pos
  have ht' : scan T p f x=0 ∨ scan T p f x=T.card := by
    by_cases hz : scan T p f x=0
    · exact Or.inl hz
    have hk := Int.le_of_dvd (lt_of_le_of_ne hh (Ne.symm hz)) hd
    omega
  have hu (b : G) (hb : b∈T) : f (x/b^p)=f (x/1^p) := by
    rcases ht' with h₀|h₁
    · rw [scan_apply] at h₀
      have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => h.pos _)).mp h₀
      exact (hz b hb).trans (hz 1 h.base).symm
    rw [scan_apply] at h₁
    have hh' : ∑ a∈T, f (x/a^p)=∑ _a∈T, (1:ℤ) := by simpa using h₁
    have hm := (sum_eq_sum_iff_of_le (fun _ _ => h.at_most _)).mp hh'
    exact (hm b hb).trans (hm 1 h.base).symm
  simpa using hu a ha

def modulus (r : ℕ) : ℕ := if r=3 then 13 else 5

theorem modulus_prime (r : ℕ) : (modulus r).Prime := by unfold modulus;split <;> decide

open Multiplicative

theorem rank_period (hr : 2≤r) (hc : fills C) (x : Multiplicative (Grid r))
    {z : Multiplicative (Grid r)} (hz : z∈restricted (tips r)) :
    occupied (by omega : 0<r) C (x/z^(modulus r))=occupied (by omega) C x := by
  have h := exact_cover (by omega : 0<r) hc
  by_cases hn : 4≤r
  · rw [modulus,ite_eq_right (by omega : r≠3)]
    exact period_root (axis hn) h x hz
  refine prime_period h (modulus_prime r) ?_ x hz
  have hv := tile_size (show 0<r by omega)
  rw [tile,card_image_of_injective _ toAdd.injective] at hv
  rw [hv]
  interval_cases r <;> decide

end Shell.Flow

end Directions
