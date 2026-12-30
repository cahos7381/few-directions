module

public import Lift30.Background.Rigidity.ShellTilingFrobenius

/-!
# Dilation for an exact covering without any assumption on periods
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
omit [DecidableEq G]

theorem flat (T : Finset G) (k : ℕ) (f : FieldFn G) (x : G)
    (hn : ∀ x, 0≤f x) : 0≤scan T k f x := by
  rw [scan_apply]
  exact sum_nonneg (fun _ _ => hn _)

theorem detect (ho : (1:G)∈T) (k : ℕ) (he : scan T k f=scan T k g)
    (hle : ∀ x, f x≤g x) : f=g := by
  funext x
  have h := congrFun he x
  rw [scan_apply,scan_apply] at h
  have hv := (sum_eq_sum_iff_of_le (s:=T) (f:=fun a => f (x/a^k)) (g:=fun a => g (x/a^k))
    (fun a _ => hle _)).mp h 1 ho
  simpa using hv

structure Perfect (T : Finset G) (f : FieldFn G) : Prop where
  base : (1:G)∈T
  pos : ∀ x, 0≤f x
  eqn : scan T 1 f=fun _ => 1

variable (h : Perfect T f)
include h

theorem Perfect.mass (A : Finset G) (k : ℕ) :
    scan T 1 (scan A k f)=fun _ => (A.card:ℤ) := by
  rw [exchange,h.eqn,scan_const]
  simp

theorem Perfect.total (x : G) : scan T 1 f x=1 := congrFun h.eqn _

theorem Perfect.prime (hk : scan T k f=fun _ => 1) (hp : p.Prime) (hd : ¬p∣T.card) :
    scan T (k*p) f=fun _ => 1 := by
  refine (detect h.base 1 (by rw [h.mass,scan_const];simp) (f:=fun _ => 1)
    (g:=scan T (k*p) f) ?_).symm
  · intro x
    have ht := prime_scan T k hp f x
    have hv := scan_power T k (p-1) f hk
    rw [Nat.sub_add_cancel hp.one_le] at hv
    rw [hv] at ht
    have hm := flat T (k*p) f x h.pos
    by_contra! hl
    rw [show scan T (k*p) f x=0 by omega,Int.modEq_iff_dvd,zero_sub,dvd_neg,
      ←Nat.cast_pow,Int.natCast_dvd_natCast] at ht
    exact hd (hp.dvd_of_dvd_pow ht)

theorem Perfect.dilate (hk : 0<k) (hd : Nat.Coprime k T.card) :
    scan T k f=fun _ => 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h₁ : k=1
    · rw [h₁,h.eqn]
    obtain ⟨p,hp,hv⟩ := Nat.exists_prime_and_dvd h₁
    obtain ⟨a,ha⟩ := hv
    have hh : 0<a := Nat.pos_of_mul_pos_left (ha ▸ hk : 0<p*a)
    have lt : a<k := by rw [ha];exact lt_mul_of_one_lt_left hh hp.one_lt
    rw [ha,Nat.coprime_mul_iff_left] at hd
    rw [ha,mul_comm]
    exact h.prime (ih a lt hh hd.2) hp (hp.coprime_iff_not_dvd.mp hd.1)

theorem Perfect.exclusive (hk : scan T k f=fun _ => 1) (ha : a∈T) (hb : b∈T)
    (hx : 0<f (x/a^k)) (hy : 0<f (x/b^k)) : a=b := by
  by_contra hn
  have hs : ({a,b} : Finset G)⊆T := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,hb⟩
  have hv := sum_le_sum_of_subset_of_nonneg (f:=fun y => f (x/y^k)) hs (fun _ _ _ => h.pos _)
  rw [sum_insert (by simpa using hn : a∉({b} : Finset G)),sum_singleton,←scan_apply,hk] at hv
  change f (x/a^k)+f (x/b^k)≤1 at hv
  omega

end Shell.Flow

end Directions
