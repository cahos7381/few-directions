/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfHexagon

/-!
# The torsion kernel of reduction in the hexagonal case
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {n m d : ℕ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}

theorem circle_kernel (v : Valuation ℂ Γ) (hh : 0<n) :
    ∃ d : ℕ, 0<d ∧ ∀ z : ℂ, z∈roots d ↔ z∈roots n ∧ v (z-1)<1 := by
  let S := (roots n).filter fun z => v (z-1)<1
  have hp : S.Nonempty := ⟨1,mem_filter.mpr ⟨one_mem_roots hh,by simp⟩⟩
  obtain ⟨a,ha,he⟩ := exists_max_image S (fun z => v (z-1)) hp
  obtain ⟨n,hn,hw⟩ := circle_ball v hh (v (a-1))
  refine ⟨n,hn,fun z => ?_⟩
  rw [hw]
  exact ⟨fun h => ⟨h.1,h.2.trans_lt (mem_filter.mp ha).2⟩,
    fun h => ⟨h.1,he z (mem_filter.mpr h)⟩⟩

theorem primitive_cube {w : ℂ} (h : IsPrimitiveRoot w 3) : w^2+w+1=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (h.ne_one (by decide)))
  linear_combination h.pow_eq_one

theorem cube_kernel (hw : ∀ z∈roots 3,v (z-1)<1) {z : ℂ} (hz : v (z^3-1)<1) :
    v (z-1)<1 := by
  by_contra! hn
  have e {x} (hx : x∈roots 3) : 1≤v (z-x) := by
    by_contra! ht
    exact (not_lt_of_ge hn) (by
      rw [show z-1=z-x+(x-1) by ring]
      exact v.map_add_lt ht (hw _ hx))
  have u := Complex.isPrimitiveRoot_exp 3 (by decide)
  generalize hu : Complex.exp _=w at u
  have h₁ : w∈roots 3 := (mem_roots (by decide)).mpr u.pow_eq_one
  have h₂ : w^2∈roots 3 := by
    rw [mem_roots (by decide),←pow_mul,mul_comm,pow_mul,u.pow_eq_one,one_pow]
  have h₃ : z^3-1=(z-1)*(z-w)*(z-w^2) := by
    linear_combination (z-1)*(z-w+1)*(primitive_cube u)
  rw [h₃,map_mul,map_mul] at hz
  exact hz.not_ge (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn (e h₁))
    (e h₂))

namespace Frame
variable (h : Frame v T X Y m)
include h

theorem kernel (hp : (halfClass T Y m 1).card=3) (hn : (halfClass T Y m (-1)).card=3) :
    ∃ d : ℕ, 0<d ∧ Nat.Coprime 6 d ∧
      ∀ z : ℂ, z∈roots d ↔ z∈roots (2*m) ∧ v (z-1)<1 := by
  obtain ⟨d,hd,he⟩ := circle_kernel v h.pos
  refine ⟨d,hd,?_,he⟩
  rw [show (6:ℕ)=2*3 by decide]
  apply Nat.Coprime.mul_left
  · apply (Nat.prime_two.coprime_iff_not_dvd).mpr
    rintro ⟨k,hk⟩
    have hw : (-1:ℂ)∈roots d := by rw [mem_roots hd,hk,pow_mul];simp
    have ht := ((he _).mp hw).2
    rw [show (-1:ℂ)-1= -2 by norm_num,v.map_neg,h.two] at ht
    exact lt_irrefl _ ht
  apply (Nat.prime_three.coprime_iff_not_dvd).mpr
  rintro ⟨k,hk⟩
  have hw (z) (hz : z∈roots 3) : v (z-1)<1 := by
    apply ((he z).mp _).2
    rw [mem_roots hd,hk,pow_mul,(mem_roots (by decide)).mp hz,one_pow]
  obtain ⟨i,hi,hi'⟩ := h.sixth hp hn
  have hsq (j) (hj : j∈T) : red v (Y j)^2=red v (Y i)^2 := by
    have hu : v (Y j/Y i)=1 := by rw [map_div₀,h.uy hj,h.uy hi,div_one]
    have ht : v (((Y j/Y i)^2)^3-1)<1 := by
      rw [←pow_mul,←red_eq (by rw [map_pow,hu,one_pow]) (map_one v).le,red_one,red_pow hu,
        red_div (h.uy hj) (h.uy hi),div_pow,show (2:ℕ)*3=6 by decide,hi' _ hj,
        div_self (pow_ne_zero _ (red_unit (h.uy hi)))]
    have he' := cube_kernel hw ht
    rw [←red_eq (by rw [map_pow,hu,one_pow]) (map_one v).le,red_one,red_pow hu,
      red_div (h.uy hj) (h.uy hi),div_pow,div_eq_one_iff_eq (pow_ne_zero _ (red_unit (h.uy hi)))] at he'
    exact he'
  obtain ⟨a,b,c,p,_⟩ := block_of_card hp
  exact p.hij (h.moved.hj p.hi p.hj
    (show red v (Y a^(m+2))=red v (Y b^(m+2)) by
      rw [h.positive p.hi p.ei,h.positive p.hj p.ej,hsq _ p.hi,hsq _ p.hj]))

end Frame
end Residue
end HalfFan

end Directions.BandGap.Lift

