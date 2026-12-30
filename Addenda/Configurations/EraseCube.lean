module

public import Addenda.Configurations.EraseZone

/-!
# The multiplicity of the cubic coordinate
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

def active (e : ℕ) := ¬e ∣ 60 ∧ ¬e ∣ 42

def hasSpin (h e : ℕ) := e ∣ h/3 ∧ ¬e ∣ 20 ∧ ¬e ∣ 14

def params (h : ℕ) (p : ℂ) := (roots h).filter fun a => Seven.narrow.test a p

def tips (h : ℕ) (p t : ℂ) := (params h p).filter fun a => spin p a = t

theorem param_iff (hp : p ≠ 0) : Seven.narrow.test t p ↔ active (scale p t) := by
  simp only [Seven.narrow,active,test_scale hp]

theorem spin_scale (hp : p ≠ 0) (k : ℕ) :
    scale p (spin p a) ∣ k ↔ scale p a ∣ 3*k := by
  have hi : (spin p a)^2/p = (a^2/p)^3 := by
    unfold spin
    field_simp
  rw [scale,scale,hi,orderOf_dvd_iff_pow_eq_one,orderOf_dvd_iff_pow_eq_one,pow_mul]

theorem spin_test (hp : p ≠ 0) :
    Seven.narrow.test a p ↔ ¬scale p (spin p a) ∣ 20 ∧ ¬scale p (spin p a) ∣ 14 := by
  rw [param_iff hp,spin_scale hp,spin_scale hp]
  rfl

theorem spin_iff (hp : p ≠ 0) : spin p a = t ↔ a^3 = -(t*p) := by
  rw [spin,div_eq_iff hp,neg_eq_iff_eq_neg]

theorem scaled_cube (hh : 0 < h) (ht : 3 ∣ h) (hp : p ∈ roots h) (he : Even h) (hx : t ∈ roots h) :
    scale p t ∣ h/3 ↔ (-(t*p))^(h/3) = 1 := by
  have hn := unit_ne (roots_unit hh hp)
  have hs := mul_mem_roots hh hx hp
  have hm : (-(t*p))^h = 1 := by rw [he.neg_pow];exact (mem_roots hh).mp hs
  have hk : ((-(t*p))^(h/3))^3 = 1 := by rw [←pow_mul,Nat.div_mul_cancel ht,hm]
  have hi : ((-(t*p))^(h/3))^2 = (t^2/p)^(h/3) := by
    rw [←pow_mul,mul_comm (h/3),pow_mul,neg_sq,mul_pow,show t^2*p^2 = (t^2/p)*p^3 by field_simp,
      mul_pow,←pow_mul p,Nat.mul_div_cancel' ht,(mem_roots hh).mp hp,mul_one]
  rw [scale,orderOf_dvd_iff_pow_eq_one,←hi]
  constructor
  · intro h₁
    rwa [pow_succ,h₁,one_mul] at hk
  intro h₁
  rw [h₁,one_pow]

theorem cube_exists (hh : 0 < h) (ht : 3 ∣ h) (hs : y^(h/3) = 1) :
    ∃ a ∈ roots h, a^3 = y := by
  have hn : 0 < h/3 := Nat.div_pos (Nat.le_of_dvd hh ht) (by decide)
  have : NeZero (h/3) := ⟨hn.ne'⟩
  obtain ⟨k,_,he⟩ := ((Apex.edge_root hh).pow_of_dvd (by decide : 3 ≠ 0) ht).eq_pow_of_pow_eq_one hs
  exact ⟨_,Twin.edge_pow hh k,by rw [←pow_mul,mul_comm k,pow_mul,he]⟩

end Deletion
end Triple

end Trace

end Directions
