module

public import Lift30.Background.Rigidity.ShellTilingRecursion

/-!
# Vanishing of the recurrence modulo a prime divisor of either parameter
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
open Pressure

theorem ShellSet.delta_odd (V : Finset G) : Odd (deltaVal V) :=
  ⟨4*lost V,by unfold deltaVal;ring⟩

omit [DecidableEq G] [CommGroup G] in
theorem eight_ne (hp : p.Prime) (ho : Odd p) : (8:ZMod p)≠0 := by
  have hn : ¬p∣8 := fun hv => by
    have h₂ := hp.dvd_of_dvd_pow (show p∣2^3 from hv)
    have : p=2 := (Nat.dvd_prime Nat.prime_two).mp h₂ |>.resolve_left hp.ne_one
    rw [this] at ho
    exact absurd ho (by decide)
  simpa using mt (ZMod.natCast_eq_zero_iff 8 p).mp hn

variable (s : ShellSet V) (h : Perfect (restricted V) f)
include s h

theorem vanish (hp : p.Prime) (ho : Odd p) :
    ∃ x, shift V f x=0 ∧ ((shift V^p) f x:ZMod p)=0 := by
  obtain ⟨y,h₀,h₂,hp'⟩ := h.gap s.sparse 2 (2*p)
  have he := odd_prime_scan V 2 hp ho f y
  rw [hp',h₀,mul_zero,sub_zero] at he
  exact ⟨y,by rw [shift_at,h₂,h₀,mul_zero,sub_zero],
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr he |>.trans (Int.cast_zero)⟩

theorem equal_roots (hp : p∣(restricted V).card) (hx : shift V f x=0) (t : ℕ) :
    (massVal V:ZMod p)*(shift V^(2*t+1)) f x=8*t*(massVal V:ZMod p)^(2*t) := by
  have hr : (massVal V:ZMod p)^2=(deltaVal V:ZMod p) := by
    rw [←Nat.cast_pow,s.relation,Nat.cast_add,Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ p).mpr hp,mul_zero,zero_add]
  induction t with
  | zero => simp [hx]
  | succ t ih =>
    rw [show 2*(t+1)+1=2*t+1+2 by omega,recurrence s h]
    push_cast
    rw [←hr,show 2*(t+1)=2*t+2 by omega,pow_add,pow_succ]
    linear_combination (massVal V:ZMod p)^2*ih

theorem hit_mass (hp : p.Prime) (hd : p∣deltaVal V ∨ p∣(restricted V).card) :
    p∣massVal V := by
  have ho : Odd p := hd.elim (ShellSet.delta_odd V |>.of_dvd_nat) s.odd.of_dvd_nat
  obtain ⟨x,hx,he⟩ := vanish s h hp ho
  have : Fact p.Prime := ⟨hp⟩
  have hn := eight_ne hp ho
  have hl := hp.one_lt
  obtain ⟨t,ht⟩ := ho
  rw [←ZMod.natCast_eq_zero_iff]
  by_contra hm
  rcases hd with hd|hd
  · rw [show shift V^p=shift V^(p-2+2) by rw [Nat.sub_add_cancel hl]] at he
    rw [recurrence s h] at he
    push_cast at he
    rw [(ZMod.natCast_eq_zero_iff _ p).mpr hd,zero_mul,add_zero] at he
    exact (mul_ne_zero hn (pow_ne_zero _ hm)) he
  have hv := equal_roots s h hd hx t
  rw [←ht,he,mul_zero] at hv
  have hu : (t:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact (mul_ne_zero (mul_ne_zero hn hu) (pow_ne_zero _ hm)) hv.symm

theorem only_five (hp : p.Prime) (hd : p∣deltaVal V ∨ p∣(restricted V).card) :
    p=5 := by
  have hn := hit_mass s h hp hd
  have hl : p∣deltaVal V := by
    rcases hd with hd|hd
    · exact hd
    have he := dvd_pow hn (by decide : (2:ℕ)≠0)
    rw [s.relation] at he
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hd 8)).mp he
  have hh := dvd_mul_of_dvd_right hn 2
  rw [show 2*massVal V=deltaVal V+5 by rw [massVal,deltaVal];ring] at hh
  exact ((Nat.dvd_prime Nat.prime_five).mp ((Nat.dvd_add_right hl).mp hh)).resolve_left hp.ne_one

theorem shell_limit : V.card=8 ∧ (restricted V).card=25 := by
  have hv := Nat.eq_prime_pow_of_unique_prime_dvd
    (show deltaVal V≠0 by unfold deltaVal;omega)
    (fun {_} hp hd => only_five s h hp (Or.inl hd))
  have ht := Nat.eq_prime_pow_of_unique_prime_dvd
    (show (restricted V).card≠0 by have := s.sparse;omega)
    (fun {_} hp hd => only_five s h hp (Or.inr hd))
  obtain ⟨hm,hn⟩ := Pressure.Cover.powers5_force s.minimum s.area hv ht
  exact ⟨by rw [s.length,hm],hn⟩

end Shell.Flow

end Directions
