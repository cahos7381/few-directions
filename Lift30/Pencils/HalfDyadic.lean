/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfCluster

/-!
# The dyadic distance spectrum of torsion vertices
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {h : ℕ} {x y z : ℂ}

theorem odd_same (hv : v 2 <1) (hh : 0<h) (ho : Odd h) (hx : x∈roots h) (hy : y∈roots h)
    (hs : v (x-y)<1) : x=y := by
  have ht := vratio (valroot v hh hy) hs
  have hu : v (x/y)=1 := by rw [map_div₀,valroot v hh hx,valroot v hh hy,div_one]
  have he : (x/y)^h=1 := by rw [div_pow,(mem_roots hh).mp hx,(mem_roots hh).mp hy,div_one]
  exact (div_eq_one_iff_eq (unit_ne (roots_unit hh hy))).mp (dyadic hv hu ht ho he)

/-- A chord of size less than one first becomes a diameter under repeated
squaring. The valuation squares at every step before that diameter. -/
theorem spectrum (hv : v 2<1) (hh : 0<h) (hx : x∈roots h) (hy : y∈roots h)
    (hs : v (x-y)<1) (hn : x≠y) :
    ∃ i : ℕ, v (x-y)^(2^i)=v 2 ∧ x^(2^i)= -y^(2^i) := by
  induction h using Nat.strong_induction_on generalizing x y with
  | ind h ih =>
    rcases Nat.even_or_odd h with h'|h'
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp h'
      by_cases he : x^2=y^2
      · have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hn
        refine ⟨0,?_,by simpa using he'⟩
        rw [pow_zero,pow_one,he',show -y-y= -(2*y) by ring,v.map_neg,map_mul,valroot v hh hy,mul_one]
      have hu : v (2*y)<1 := by rwa [map_mul,valroot v hh hy,mul_one]
      have ht : v (x+y)<1 := by
        rw [show x+y=(x-y)+2*y by ring];exact v.map_add_lt hs hu
      have hf : v (x^2-y^2)=v (x-y)*v (x+y) := by
        rw [show x^2-y^2=(x-y)*(x+y) by ring,map_mul]
      have hl : v (x^2-y^2)<1 := by
        rw [hf]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.le zero_le) (by rwa [mul_one])
      have hm : 0<m := by omega
      obtain ⟨i,hi,he'⟩ := ih m (by omega) hm
        ((mem_roots hm).mpr (by rw [←pow_mul];exact (mem_roots hh).mp hx))
        ((mem_roots hm).mpr (by rw [←pow_mul];exact (mem_roots hh).mp hy)) hl he
      have hq : v 2 ≤ v (x^2-y^2) := by
        rw [←hi]
        exact pow_le_of_le_one zero_le hl.le (by positivity)
      have hz : v (2*y)<v (x-y) := by
        rw [map_mul,valroot v hh hy,mul_one]
        refine hq.trans_lt ?_
        rw [hf]
        exact (mul_lt_mul_of_pos_left ht (pos_iff_ne_zero.mpr
          (by simpa using sub_ne_zero.mpr hn))).trans_eq (mul_one _)
      have hx' : v (x+y)=v (x-y) := by
        rw [show x+y=(x-y)+2*y by ring,v.map_add_eq_of_lt_left hz]
      rw [hf,hx',←pow_two,←pow_mul] at hi
      rw [←pow_mul,←pow_mul] at he'
      exact ⟨i+1,by rw [pow_succ',←hi],by rwa [pow_succ']⟩
    exact (hn (odd_same hv hh h' hx hy hs)).elim

theorem levels {a b t : Γ} {i j : ℕ}
    (ha : a^(2^i)=t) (hb : b^(2^j)=t) (hu : b<1) (hl : a<b) : a≤b^2 := by
  have hij : i<j := by
    by_contra! hji
    have hs := pow_le_pow_of_le_one zero_le (hl.trans hu).le
      (Nat.pow_le_pow_right (show 0<2 by decide) hji)
    have ht := hs.trans_lt (pow_lt_pow_left₀ hl zero_le (by positivity))
    rw [ha,hb] at ht
    exact lt_irrefl _ ht
  by_contra! hn
  have hs := pow_le_pow_of_le_one zero_le hu.le
    (Nat.pow_le_pow_right (show 0<2 by decide) (show i+1≤j from hij))
  rw [pow_succ',pow_mul] at hs
  have ht := hs.trans_lt (pow_lt_pow_left₀ hn zero_le (by positivity))
  rw [ha,hb] at ht
  exact lt_irrefl _ ht

theorem step (hv : v 2<1) {a b : ℂ} (hh : 0<h) (hx : x∈roots h) (hy : y∈roots h)
    (ha : a∈roots h) (hb : b∈roots h) (hn : x≠y)
    (hl : v (x-y)<v (a-b)) (hu : v (a-b)≤1) : v (x-y)≤v (a-b)^2 := by
  rcases hu.eq_or_lt with hu|hu
  · rw [hu,one_pow];exact hl.le.trans hu.le
  obtain ⟨i,hi,_⟩ := spectrum hv hh hx hy (hl.trans hu) hn
  have hab : a≠b := by rintro rfl;rw [sub_self,map_zero] at hl;exact (not_lt_of_ge zero_le hl)
  obtain ⟨j,hj,_⟩ := spectrum hv hh ha hb hu hab
  exact levels hi hj hu hl

theorem no_equilateral (hv : v 2<1) (hh : 0<h) (hx : x∈roots h) (hy : y∈roots h)
    (hz : z∈roots h) (hxy : x≠y) (hyz : y≠z) (hxz : x≠z)
    (he : v (x-y)=v (y-z)) (hf : v (x-z)=v (y-z)) (hs : v (y-z)<1) : False := by
  obtain ⟨i,hi,hi'⟩ := spectrum hv hh hx hy (he.trans_lt hs) hxy
  obtain ⟨j,hj,hj'⟩ := spectrum hv hh hx hz (hf.trans_lt hs) hxz
  obtain ⟨k,hk,hk'⟩ := spectrum hv hh hy hz hs hyz
  have hp : 0<v (y-z) := pos_iff_ne_zero.mpr (by simpa using sub_ne_zero.mpr hyz)
  have hu (r : ℕ) (h : v (y-z)^(2^r)=v 2) : r=k := by
    apply (pow_right_strictMono₀ (show (1:ℕ)<2 by decide)).injective
    exact (pow_right_strictAnti₀ hp hs).injective (h.trans hk.symm)
  rw [he] at hi
  rw [hf] at hj
  rw [hu i hi] at hi'
  rw [hu j hj] at hj'
  have ht := neg_injective (hi'.symm.trans hj')
  exact pow_ne_zero _ (unit_ne (roots_unit hh hz)) (neg_eq_self.mp (hk'.symm.trans ht))

end Residue
end HalfFan

end Directions.BandGap.Lift

