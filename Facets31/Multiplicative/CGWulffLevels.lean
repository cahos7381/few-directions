/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDShadow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Multiplicative simplices, including arbitrary collisions among monomials. -/

namespace ComplexGap

namespace Wulff

open scoped Topology

open TaperD
open scoped Pointwise

abbrev Group := Additive ℂˣ

local instance (priority := high) : DecidableEq Group := fun _ _ => Classical.propDecidable _

def scalar (x : Group) : ℂ := (x.toMul:ℂ)

theorem scalar_inj : Function.Injective scalar :=
  Units.val_injective.comp Additive.toMul.injective

variable {d n m : ℕ} {q : Fin d → ℂˣ} {x y r : ℂ}

def generators (q : Fin d → ℂˣ) : Fin (d+1) → Group :=
  Fin.cons 0 (fun i => Additive.ofMul (q i))

def levels (q : Fin d → ℂˣ) (n : ℕ) :=
  (piece (generators q) n).image scalar

theorem exact_card (q : Fin d → ℂˣ) (n : ℕ) :
    (levels q n).card=(piece (generators q) n).card :=
  card_image_of_injective _ scalar_inj

theorem nonzero (hx : x∈levels q n) : x≠0 := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact u.toMul.ne_zero

theorem step (hr : r=1 ∨ ∃ i,r=(q i:ℂ)) (hx : x∈levels q n) :
    r*x∈levels q (n+1) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi⟩ : ∃ i, scalar (generators q i)=r := by
    rcases hr with rfl | ⟨i,rfl⟩
    · exact ⟨0,by simp [generators,scalar]⟩
    exact ⟨i.succ,by simp [generators,scalar]⟩
  exact mem_image.mpr ⟨_,piece_step hu i,by rw [←hi,mul_comm];rfl⟩

theorem incl (q : Fin d → ℂˣ) (n : ℕ) : levels q n ⊆ levels q (n+1) := by
  intro x hx
  simpa using step (r:=1) (Or.inl rfl) hx

theorem one (q : Fin d → ℂˣ) (n : ℕ) : 1∈levels q n := by
  induction n with
  | zero => simp [levels,piece_zero,scalar]
  | succ n ih => exact incl q n ih

theorem multiply (hx : x∈levels q n) (hy : y∈levels q m) :
    x*y∈levels q (n+m) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  have h : a+b∈words d (n+m) := mem_words.mpr (by
    simp only [Pi.add_apply,sum_add_distrib,mem_words.mp ha,mem_words.mp hb])
  have hv : value (generators q) (a+b) = value (generators q) a + value (generators q) b := by
    simp [value,add_smul,sum_add_distrib]
  exact mem_image.mpr ⟨_,mem_image_of_mem _ h,by rw [hv];rfl⟩

def power (q : Fin d → ℂˣ) (a : Fin d → ℕ) := ∏ i,(q i:ℂ)^(a i)

theorem power_mem (q : Fin d → ℂˣ) {a : Fin d → ℕ} (ha : ∑ i,a i ≤ n) :
    power q a∈levels q n := by
  let w : Word d := Fin.cons (n-∑ i,a i) a
  have hw : w∈words d n := by
    apply mem_words.mpr
    simp only [Fin.sum_univ_succ,w,Fin.cons_zero,Fin.cons_succ,Nat.sub_add_cancel ha]
  refine mem_image.mpr ⟨_,mem_image_of_mem _ hw,?_⟩
  simp only [scalar,value,Fin.sum_univ_succ,generators,Fin.cons_zero,smul_zero,zero_add,w,
    Fin.cons_succ,toMul_sum,toMul_nsmul,toMul_ofMul,Units.coe_prod,Units.val_pow_eq_pow_val,power]

theorem count (q : Fin d → ℂˣ) (n : ℕ) :
    (levels q n).card ≤ (n+d).choose d := (exact_card q n).trans_le (piece_card ..)

theorem boundary (q : Fin d → ℂˣ) (n : ℕ) :
    n*(levels q (n+1) \ levels q n).card ≤ d*(levels q n).card := by
  have h := shadow (0:Finset Group) (generators q) n
  rw [zero_add,zero_add,←exact_card,←exact_card] at h
  have hc := card_sdiff_add_card_eq_card (incl q n)
  nlinarith only [h,hc,congrArg (fun j => n*j) hc]

end Wulff

end ComplexGap

end Directions.Critical
