module

public import Lift30.Background.Rigidity.ShellPeriodSpan

/-!
# Reduction to a finite space of residues without losing any translation tilings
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
abbrev Space (r p : ℕ) := Fin r → ZMod p

def reduce (r p : ℕ) : Grid r →+ Space r p where
  toFun x i := (x i:ZMod p)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem reduce_at (x : Grid r) (p : ℕ) (i : Fin r) : reduce r p x i=(x i:ZMod p) := rfl

theorem lift_even [NeZero p] (hp : Odd p) (x : Space r p) :
    ∃ v∈evenGrid r, reduce r p v=x := by
  let a : Grid r := fun i => (x i).val
  refine ⟨(p+1) • a,?_,?_⟩
  · obtain ⟨b,hb⟩ := hp
    rw [show p+1=(b+1)+(b+1) by omega,add_nsmul]
    exact twice_even _
  funext i
  rw [reduce_at,Pi.smul_apply,nsmul_eq_mul]
  simp [a]

variable {v w : Grid r}

theorem reduce_eq (hp : Odd p) (hv : v∈evenGrid r) (hw : w∈evenGrid r)
    (he : reduce r p v=reduce r p w) : ∃ z∈evenGrid r, v=w+p • z := by
  have ht (i) : (p:ℤ)∣v i-w i := by
    have hh := congrFun he.symm i
    rw [reduce_at,reduce_at,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at hh
    exact hh
  choose z hz using ht
  have hh : v-w=p • z := by
    funext i
    rw [Pi.sub_apply,hz,Pi.smul_apply,nsmul_eq_mul]
  refine ⟨z,?_,by rw [←hh,add_sub_cancel]⟩
  have h := (evenGrid r).sub_mem hv hw
  rw [hh,even_iff] at h
  simp only [Pi.smul_apply,nsmul_eq_mul,←mul_sum] at h
  obtain ⟨k,hk⟩ := hp
  have hb : (p:ℤ)=2*(k:ℤ)+1 := by omega
  rw [hb,add_mul,one_mul,mul_assoc] at h
  exact (dvd_add_right (dvd_mul_right ..)).mp h

theorem same_residue (hr : 2≤r) (hc : fills C) (hv : v∈evenGrid r)
    (hw : w∈evenGrid r) (he : reduce r (modulus r) v=reduce r (modulus r) w) :
    v∈C ↔ w∈C := by
  obtain ⟨z,hz,h⟩ := reduce_eq (by unfold modulus;split <;> decide) hv hw he
  rw [h,translate_add hr hc w hz]

def solutions (r : ℕ) := {C : Set (Grid r) | fills C}

def covers (B : Set (Space r p)) :=
  ∀ x, ∃! t, t∈tile r ∧ x-reduce r p t∈B

def finiteModels (r p : ℕ) := {B : Set (Space r p) | covers B}

def pull (B : Set (Space r p)) : Set (Grid r) :=
  {x | x∈evenGrid r ∧ reduce r p x∈B}

def push (p : ℕ) (C : Set (Grid r)) : Set (Space r p) := reduce r p '' C

theorem fill_iff :
    fills C ↔ C⊆(evenGrid r : Set (Grid r)) ∧
      ∀ x∈evenGrid r, ∃! t, t∈tile r ∧ x-t∈C := by
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    obtain ⟨a,⟨ha,ht⟩,he⟩ := h x hx
    refine ⟨x-a,⟨ht,by simpa⟩,?_⟩
    rintro t ⟨hu,hh⟩
    rw [←he _ ⟨hh,by simpa⟩,sub_sub_cancel]
  intro h x hx
  obtain ⟨a,⟨ha,ht⟩,he⟩ := h x hx
  refine ⟨x-a,⟨ht,by simpa⟩,?_⟩
  rintro t ⟨hu,hh⟩
  rw [←he _ ⟨hh,by simpa⟩,sub_sub_cancel]

variable {B : Set (Space r p)}

theorem pull_iff [NeZero p] (hr : 0<r) (hp : Odd p) : fills (pull B) ↔ covers B := by
  have he (x : Grid r) (hx : x∈evenGrid r) (t : Grid r) :
      t∈tile r ∧ x-t∈pull B ↔ t∈tile r ∧ reduce r p x-reduce r p t∈B := by
    rw [←map_sub]
    exact and_congr_right (fun ht => and_iff_right ((evenGrid r).sub_mem hx (tile_sub hr ht)))
  rw [fill_iff]
  constructor
  · intro hc x
    obtain ⟨v,hv,rfl⟩ := lift_even hp x
    exact (existsUnique_congr (he v hv)).mp (hc.2 v hv)
  exact fun h => ⟨fun _ hx => hx.1,fun x hx => (existsUnique_congr (he x hx)).mpr (h _)⟩

theorem pull_push (hr : 2≤r) (hc : fills C) : pull (push (modulus r) C)=C := by
  ext x
  constructor
  · rintro ⟨hx,v,hv,he⟩
    exact (same_residue hr hc (hc.1 hv) hx he).mp hv
  exact fun hx => ⟨hc.1 hx,x,hx,rfl⟩

theorem push_pull [NeZero p] (hp : Odd p) : push p (pull B)=B := by
  ext x
  constructor
  · rintro ⟨v,⟨-,hv⟩,rfl⟩
    exact hv
  intro hx
  obtain ⟨v,hv,rfl⟩ := lift_even hp x
  exact ⟨v,⟨hv,hx⟩,rfl⟩

theorem modulus_odd (r : ℕ) : Odd (modulus r) := by unfold modulus;split <;> decide

theorem finite_correspondence (hr : 2≤r) :
    Set.BijOn pull (finiteModels r (modulus r)) (solutions r) := by
  have : NeZero (modulus r) := ⟨(modulus_prime r).ne_zero⟩
  have ht (B : Set (Space r (modulus r))) : pull B∈solutions r ↔ B∈finiteModels r (modulus r) :=
    pull_iff (by omega) (modulus_odd r)
  refine ⟨fun B => (ht B).mpr,?_,?_⟩
  · intro B _ D _ he
    have hv := congrArg (push (modulus r)) he
    rwa [push_pull (modulus_odd r),push_pull (modulus_odd r)] at hv
  intro C hc
  have hh := pull_push hr (show fills C from hc)
  exact ⟨_,(ht _).mp (by rwa [hh]),hh⟩

theorem finite_solutions (hr : 2≤r) : (solutions r).Finite := by
  have : NeZero (modulus r) := ⟨(modulus_prime r).ne_zero⟩
  rw [←(finite_correspondence hr).image_eq]
  exact (Set.toFinite _).image _

end Shell.Flow

end Directions
