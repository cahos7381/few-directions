module

public import Lift30.Background.Rigidity.ShellPeriodScaling

/-!
# A boundary edge forces the second iterate to return to the initial value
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
theorem unanimous (h : Perfect T f) (ha : a∈V)
    (he : scan V k f x=V.card*f x) : f (x/a^k)=f x := by
  have h₀ := h.pos x
  have h₁ := h.at_most x
  rw [scan_apply,←nsmul_eq_mul,←sum_const] at he
  rcases (show f x=0 ∨ f x=1 by omega) with hx|hx
  · exact ((sum_eq_sum_iff_of_le (fun y _ => hx ▸ h.pos (x/y^k))).mp he.symm a ha).symm
  exact (sum_eq_sum_iff_of_le (fun y _ => hx ▸ h.at_most (x/y^k))).mp he a ha

variable (s : ShellSet V) (h : Perfect (restricted V) f)
include s h

theorem swap (ha : a∈V) (he : f (x/a^10)≠f x) : alternate V f x=f (x/a^10) := by
  have hn : alternate V f x≠f x := by
    intro hv
    apply he
    apply unanimous h ha
    rw [switch_eq s h,hv,(shell_limit s h).1]
    ring
  have := switch s h x
  have := h.pos x
  have := h.at_most x
  have := h.pos (x/a^10)
  have := h.at_most (x/a^10)
  omega

theorem second (ha : a∈V) (he : f (x/a^10)≠f x) :
    alternate V (alternate V f) x=f x := by
  have hv := swap s h ha he
  have hl : alternate V f (x/a^10)=f x := by
    have hf : x/a^10/(a⁻¹)^10=x := by rw [inv_pow,div_inv_eq_mul,div_mul_cancel]
    have hm := swap s h (s.inv ha) (x:=x/a^10) (by rw [hf];exact he.symm)
    rwa [hf] at hm
  rw [swap s (new_tiling s h) ha (by rwa [hl,hv,ne_comm]),hl]

theorem two_walks (x : G) :
    scan V 10 (scan V 10 f) x=9*f x+30*alternate V f x+
      25*alternate V (alternate V f) x := by
  rw [funext (switch_eq s h)]
  have he := switch_eq s (new_tiling s h) x
  have hv := switch_eq s h x
  simp only [scan_apply,sum_add_distrib,←mul_sum] at he hv ⊢
  omega

theorem boundary_return (ha : a∈V) (he : f (x/a^10)≠f x) :
    scan V 20 f x=8*f x := by
  have hu := prime_scan V 10 Nat.prime_two f x
  rw [sq,mul_apply_eq_comp,two_walks s h,second s h ha he,show 10*2=20 by decide] at hu
  have ht : scan V 20 f x=3*f x ∨ scan V 20 f x=3*f x+5 :=
    factor_five s h (match_four s h) x
  unfold Int.ModEq at hu
  have := h.pos x
  have := h.at_most x
  omega

theorem opposite (ha : a∈V) (he : f (x/a^10)≠f x) : f (x/(a⁻¹)^10)=f (x/a^10) := by
  have hf : x/a^10/(a⁻¹)^10=x := by rw [inv_pow,div_inv_eq_mul,div_mul_cancel]
  have ht := boundary_return s h (s.inv ha) (x:=x/a^10) (by rw [hf];exact he.symm)
  have hv := unanimous h (s.inv ha) (k:=20) (x:=x/a^10) (by rw [ht,(shell_limit s h).1];norm_num)
  rw [inv_pow,div_inv_eq_mul,show (20:ℕ)=10+10 by decide,pow_add,←mul_assoc,div_mul_cancel,
    ←div_inv_eq_mul,←inv_pow] at hv
  exact hv

theorem opposite_same (x : G) (ha : a∈V) : f (x/(a⁻¹)^10)=f (x/a^10) := by
  by_cases he : f (x/a^10)=f x
  · by_cases hh : f (x/(a⁻¹)^10)=f x
    · exact hh.trans he.symm
    have hv := opposite s h (s.inv ha) hh
    rwa [inv_inv,eq_comm] at hv
  exact opposite s h ha he

theorem ten_even (x : G) : (2:ℤ)∣scan V 10 f x := by
  have he : (scan V 10 f x:ZMod 2)=0 := by
    rw [scan_apply,Int.cast_sum]
    apply sum_involution (fun a _ => a⁻¹)
    · intro y hy
      rw [opposite_same s h x hy,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
    · exact fun y hy _ => (s.distinct hy).symm
    · exact fun y _ => inv_inv y
    · exact fun y hy => s.inv hy
  have hv : (0:ℤ) ≡ scan V 10 f x [ZMOD ((2:ℕ):ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_zero,he]
  rw [Int.modEq_iff_dvd,sub_zero] at hv
  exact hv

theorem period_ten (x : G) (ha : a∈V) : f (x/a^10)=f x := by
  have he := ten_even s h x
  have ht : scan V 10 f x=3*f x ∨ scan V 10 f x=3*f x+5 := factor_five s h (k:=2) rfl x
  have h₀ := h.pos x
  have h₁ := h.at_most x
  apply unanimous h ha
  rw [(shell_limit s h).1]
  norm_num
  omega

end Shell.Flow

end Directions
