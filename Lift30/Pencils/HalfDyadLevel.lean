/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadSelect

/-!
# The two consecutive levels of all dyadic equality cases
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu
namespace Dyad

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {k h : ℕ} {F : Form} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}
  {a b c d x y : ℂ} {q : Γ}

theorem common (e : Expands v T X Y) (hi : Set.InjOn Y ↑T) {i : ι} (h₀ : i∈T) :
    ∃ q : Γ, 0<q ∧ q<1 ∧ ∀ j∈T,∀ l∈T, v (X j-X l)=q*v (Y j-Y l) := by
  obtain ⟨q,hq,hq',he⟩ := e _ h₀
  refine ⟨q,hq,hq',?_⟩
  intro j hj
  by_cases ht : j=i
  · rw [ht];exact he
  obtain ⟨r,_,_,hr⟩ := e j hj
  have h : r=q := by
    apply mul_right_cancel₀ (show v (Y j-Y i)≠0 by simpa using sub_ne_zero.mpr (fun h => ht (hi hj h₀ h) : Y j≠Y i))
    rw [←hr i h₀,v.map_sub_swap (X j),he j hj,v.map_sub_swap (Y i)]
  rwa [←h]

theorem close_level (hv : v 2<1) (hh : 0<h) (ha : a∈roots h) (hb : b∈roots h)
    (hc : c∈roots h) (hd : d∈roots h) (hx : x∈roots h) (hy : y∈roots h)
    (hne : a≠b) (hq : 0<q) (hu : q<1) (hl : v (x-y)<1) (hh' : v (c-d)=q)
    (he : v (a-b)=q*v (x-y)) :
    v (x-y)=q ∧ v (a-b)=q^2 := by
  have hp : 0<v (x-y) := by
    apply pos_iff_ne_zero.mpr
    intro e;rw [e,mul_zero] at he
    exact hne (sub_eq_zero.mp ((map_eq_zero v).mp he))
  have h₁ := step hv hh ha hb hx hy hne (by rw [he];exact (mul_lt_mul_of_pos_right hu hp).trans_eq (one_mul _)) hl.le
  have h₂ := step hv hh ha hb hc hd hne (by rw [he,hh'];exact (mul_lt_mul_of_pos_left hl hq).trans_eq (mul_one _)) (hh'.trans_le hu.le)
  rw [he,sq] at h₁
  rw [he,hh',sq] at h₂
  have ht := (le_of_mul_le_mul_left h₂ hq).antisymm (le_of_mul_le_mul_right h₁ hp)
  exact ⟨ht,by rw [he,ht,sq]⟩

theorem opposite (hv : v 2<1) (hh : 0<h) (hx : x∈roots h) (hy : y∈roots h)
    (hs : v (x-y)<1) (hl : v (x-y)^(2^k)=v 2) : (x/y)^(2^k)= -1 := by
  have hn : x≠y := by
    rintro rfl
    rw [sub_self,map_zero,zero_pow (by positivity)] at hl
    exact (show v 2≠0 by simp) hl.symm
  obtain ⟨i,h₁,h₂⟩ := spectrum hv hh hx hy hs hn
  have hp : 0<v (x-y) := pos_iff_ne_zero.mpr (by simpa using sub_ne_zero.mpr hn)
  rw [div_pow, (pow_right_strictAnti₀ hp hs).injective (hl.trans h₁.symm), h₂,neg_div,
    div_self (pow_ne_zero _ (unit_ne (roots_unit hh hy)))]

theorem ratio_level (hv : v y=1) : v (x/y-1)=v (x-y) := by
  have hn : y≠0 := by intro h;rw [h,map_zero] at hv;exact zero_ne_one hv
  rw [div_sub_one hn,map_div₀,hv,div_one]


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
