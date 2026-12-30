/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Eight
public import Fourteen.Puncture

/-!
# Twelve vertices off the unique antipodal pair
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

variable {A B X : Finset ℂ} {x y z c w : ℂ} {h : ℕ} {i : Fin 5}

def core (A : Finset ℂ) : Finset ℂ := {x ∈ A | -x ∉ A}

theorem core_sub (A : Finset ℂ) : core A ⊆ A := filter_subset ..

theorem Extremal.axis (ha : Extremal A) :
    ∃ z : ℂ, z ≠ 0 ∧ z ∈ A ∧ -z ∈ A ∧ ∀ x ∈ A, -x ∈ A → x=z ∨ x= -z := by
  have hw := Apex.edge_root (by decide : 0 < 60)
  obtain ⟨i,t,⟨k,hk,ht⟩,rfl⟩ := (extremal_iff hw).mp ha
  have hn := unit_ne (norm_eq_one_of_pow_eq_one ht hk.ne')
  refine ⟨t,hn,mem_image.mpr ⟨_,model_one _ _,mul_one t⟩,
    mem_image.mpr ⟨_,model_neg_one hw _,mul_neg_one t⟩,?_⟩
  intro x hx hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hv
  have e : v= -u := mul_left_cancel₀ hn (by rw [mul_neg,he])
  rcases model_axis hw hu (e ▸ hv) with rfl|rfl
  · exact .inl (mul_one t)
  exact .inr (mul_neg_one t)

theorem Extremal.unique_axis (ha : Extremal A) (hx : x ∈ A) (hx' : -x ∈ A)
    (hy : y ∈ A) (hy' : -y ∈ A) : y=x ∨ y= -x := by
  obtain ⟨z,_,_,_,h⟩ := ha.axis
  rcases h x hx hx' with rfl|rfl
  · exact h y hy hy'
  simpa only [neg_neg,or_comm] using h y hy hy'

theorem Extremal.core_card (ha : Extremal A) : (core A).card=12 := by
  obtain ⟨z,hn,hz,hw,h⟩ := ha.axis
  have h₁ : A.filter (fun x => -x ∈ A) = {z,-z} := by
    ext x
    rw [mem_filter,mem_insert,mem_singleton]
    refine ⟨fun t => h x t.1 t.2,?_⟩
    rintro (rfl|rfl)
    · exact ⟨hz,hw⟩
    exact ⟨hw,by simpa using hz⟩
  have h₂ : z ≠ -z := fun he => hn (by linear_combination he/2)
  have ht := card_filter_add_card_filter_not (s:=A) (p:=fun x => -x ∈ A)
  rw [h₁,card_pair h₂,ha.1] at ht
  unfold core
  omega

theorem off_axis_parity (i : Fin 5) :
    ∀ a ∈ labels i, a ≠ 0 → a ≠ 30 → a%2 = if i=0 then 0 else 1 := by
  fin_cases i <;> decide

theorem core_phase (hw : IsPrimitiveRoot w 60)
    (hx : x ∈ core ((model w i).image (z*·))) :
    x^30 = z^30*(-1 : ℂ)^(if i=0 then 0 else 1 : ℕ) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  have hn := (mem_filter.mp hx).2
  have hp : a≠0 := by
    rintro rfl
    apply hn
    exact mem_image.mpr ⟨_,model_neg_one hw i,by simp⟩
  have hq : a≠30 := by
    rintro rfl
    apply hn
    exact mem_image.mpr ⟨_,model_one w i,by rw [phase_half hw];simp⟩
  rw [mul_pow,←pow_mul,mul_comm a,pow_mul,phase_half hw,←off_axis_parity i a ha hp hq]
  congr 1
  conv => lhs; rw [← Nat.mod_add_div a 2,pow_add,pow_mul]
  norm_num

theorem Extremal.core_thirty (ha : Extremal A) (hx : x ∈ core A) (hy : y ∈ core A) :
    x^30=y^30 := by
  have hw := Apex.edge_root (by decide : 0 < 60)
  obtain ⟨i,t,_,rfl⟩ := (extremal_iff hw).mp ha
  exact (core_phase hw hx).trans (core_phase hw hy).symm

end Fourteen
