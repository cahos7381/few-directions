/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadInterpolate

/-!
# Dyadic distances read from powers of torsion parameters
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
  {k i j : ℕ} {x y w : ℂ} {q : Γ}

theorem first (hi : x^(2^i)= -1) (hj : x^(2^j)= -1) : j ≤ i := by
  by_contra! hn
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  rw [hn,pow_add,pow_succ,pow_mul,pow_mul,hi] at hj
  norm_num at hj

theorem level (hv : v 2<1) (hx : x^(2^k)= -1) : v (x-1)^(2^k)=v 2 := by
  have hr : x^(2^(k+1))=1 := by rw [pow_succ,pow_mul,hx];norm_num
  have hs := dyadic_close hv hr
  have hx' : x≠1 := by intro h;rw [h,one_pow] at hx;norm_num at hx
  obtain ⟨j,hj,hj'⟩ := spectrum hv (by positivity) ((mem_roots (by positivity)).mpr hr)
    (one_mem_roots (by positivity)) hs hx'
  rw [one_pow] at hj'
  rwa [(first hj' hx).antisymm (first hx hj')]

theorem pure (hx : Sign (x^(2^k))) : v x=1 :=
  valroot v (by positivity) ((mem_roots (by positivity)).mpr (rooted hx))

theorem pure_close (hv : v 2<1) (hx : Sign (x^(2^k))) : v (x-1)<1 :=
  dyadic_close hv (k:=k+1) (by rw [pow_succ'];exact rooted hx)

theorem distance (hv : v 2<1) (hq : q^(2^k)=v 2) (hy : v y=1)
    (hx : x^(2^k)= -y^(2^k)) : v (x-y)=q := by
  have hp : y≠0 := by intro he;rw [he,map_zero] at hy;exact zero_ne_one hy
  have hu := level hv (x:=x/y) (k:=k)
    (by rw [div_pow,hx,neg_div,div_self (pow_ne_zero _ hp)])
  rw [ratio_level hy] at hu
  apply le_antisymm <;> by_contra! he <;>
    have hh := pow_lt_pow_left₀ he zero_le (show (2^k:ℕ)≠0 by positivity) <;>
    rw [hu,hq] at hh <;> exact lt_irrefl _ hh

theorem separate (hv : v 2<1) (hw : IsPrimitiveRoot w 3) (hx : Sign (x^(2^i)))
    (hy : Sign (y^(2^j))) : v (x-w*y)=1 := by
  have hr := (mem_roots (show 0<3 by decide)).mpr hw.pow_eq_one
  have hw' := valroot v (by decide) hr
  have h₂ : v (w*y)=1 := by rw [map_mul,hw',pure hy,mul_one]
  apply (v.map_sub_le (pure hx).le h₂.le).eq_or_lt.resolve_right
  intro he
  have ht := v.map_sub_lt (pure_close hv hx) he
  rw [show x-1-(x-w*y)=w*y-1 by ring] at ht
  have hu := v.map_sub_lt ht (show v (w*(y-1))<1 by
    rw [map_mul,hw',one_mul];exact pure_close hv hy)
  rw [show w*y-1-w*(y-1)=w-1 by ring] at hu
  exact hw.ne_one (by decide) (odd_same hv (by decide) (by decide) hr (one_mem_roots (by positivity)) hu)


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
