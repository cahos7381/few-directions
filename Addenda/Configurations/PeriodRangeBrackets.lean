module

public import Addenda.Configurations.PeriodRangePadding

/-!
# Reading the generating addition equations through the wrap at a full turn
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}
variable {η : ℕ → ι}

def marks (a : ι) (f : ι → ℝ) (S : Finset ℕ) (d : ℕ) (η : ℕ → ι) :=
  η 0=a ∧ η d=a ∧ ∀ i∈S,f (η i)=(i:ℝ)/d

def past (d : ℕ) (η : ℕ → ι) (g : ι → ℝ) (c : ℝ) (j : ℕ) :=
  if j=d then c else g (η j)

theorem seed.lt (hs : seed S d) (hi : n∈S) : n<d := mem_range.mp (hs.1 hi)

theorem seed.pos (hs : seed S d) : 0<d := hs.lt hs.2.1

theorem extend_inside (hs : seed S d) (hj : n∈S) :
    past d η g c n=g (η n) := ite_eq_right (hs.lt hj).ne

theorem mark_step (hs : seed S d) (hm : marks a f S d η)
    (hg : obeys a f g c) (hj : n∈insert d S)
    (hu : N∈S) (hv : J∈S) (hz : K∈S) (he : N+J=n+K) :
    past d η g c N+past d η g c J=
      past d η g c n+past d η g c K := by
  rw [extend_inside hs hu,extend_inside hs hv,extend_inside hs hz]
  have ha : (N:ℝ)+(J:ℝ)=(n:ℝ)+K := by exact_mod_cast he
  rcases mem_insert.mp hj with hj|hj
  · subst n
    have hd : (d:ℝ)≠0 := by exact_mod_cast hs.pos.ne'
    have hf : f a=0 := by
      have hw := hm.2.2 0 hs.2.1
      rwa [hm.1,Nat.cast_zero,zero_div] at hw
    have hw : f (η N)+f (η J)=f a+f (η K)+((1:ℤ):ℝ) := by
      rw [hm.2.2 N hu,hm.2.2 J hv,hm.2.2 K hz,hf,←add_div,ha,add_div,div_self hd]
      push_cast;ring
    have hh := hg.2 _ _ _ _ 1 (by decide) hw
    rw [hg.1,Int.cast_one] at hh
    rw [past,ite_eq_left rfl]
    linarith
  rw [extend_inside hs hj]
  have hw : f (η N)+f (η J)=f (η n)+f (η K)+((0:ℤ):ℝ) := by
    rw [hm.2.2 _ hu,hm.2.2 _ hv,hm.2.2 _ hj,hm.2.2 _ hz,Int.cast_zero,add_zero,
      ←add_div,←add_div,ha]
  simpa only [Int.cast_zero,zero_mul,add_zero] using hg.2 _ _ _ _ 0 (by decide) hw

end PeriodRange

end Directions
