/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgUpper
public import Toric31.Growth.CGShapeTorsion

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite strings in an infinite cyclic direction. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Shape
variable {D j f w : ℕ} {Q : Fin D → ℂˣ} {T E : Finset ℂ} {a y : ℂ} {κ : ℝ}

def tips (u : ℂ) (T : Finset ℂ) := T.filter fun x => x*u∉T

theorem exit_time (hu : u≠0) (hi : Infinite u) (hx : x≠0) (T : Finset ℂ) :
    ∃ n : ℕ,x*u^n∉T := by
  by_contra! h
  have he {m n : ℕ} (hm : m<n) : u^m≠u^n := by
    intro he
    apply hi (n-m) (Nat.sub_pos_of_lt hm)
    apply mul_left_cancel₀ (pow_ne_zero m hu)
    rw [←pow_add,Nat.add_sub_of_le hm.le,mul_one,he]
  have hin : Function.Injective (fun n : ℕ => x*u^n) := by
    intro i j hh
    have hz := mul_left_cancel₀ hx hh
    exact le_antisymm (le_of_not_gt fun h => he h hz.symm) (le_of_not_gt fun h => he h hz)
  have hs : (range (T.card+1)).image (fun n => x*u^n) ⊆ T :=
    image_subset_iff.mpr (fun n _ => h n)
  have hc := card_le_card hs
  rw [card_image_of_injective _ hin,card_range] at hc
  omega

theorem top_hit (hu : u≠0) (hi : Infinite u) (ht : ∀ y∈T,y≠0) (hx : x∈T) :
    ∃ z : ℕ,x*u^z∈tips u T ∧ ∀ j≤z,x*u^j∈T := by
  have he := exit_time hu hi (ht x hx) T
  have h₀ : 0<Nat.find he := (Nat.find_pos he).mpr (by simpa using hx)
  let z := Nat.find he-1
  have hm : ∀ j≤z,x*u^j∈T := fun j hj =>
    not_not.mp (Nat.find_min he (by unfold z at hj;omega))
  refine ⟨z,mem_filter.mpr ⟨hm _ le_rfl,?_⟩,hm⟩
  rw [mul_assoc,←pow_succ,show z+1=Nat.find he by unfold z;omega]
  exact Nat.find_spec he

theorem backwards (hu : u≠0) (hi : Infinite u) (ht : ∀ y∈T,y≠0) :
    ∃ l : ℂ → ℕ,∀ y∈tips u T,1≤l y ∧ y/u^(l y)∉T ∧ ∀ j<l y,y/u^j∈T := by
  have hii : Infinite u⁻¹ := by
    intro n hn he
    rw [inv_pow,inv_eq_one] at he
    exact hi n hn he
  have h (y : ℂ) (hy : y∈tips u T) :
      ∃ n : ℕ,1≤n ∧ y/u^n∉T ∧ ∀ j<n,y/u^j∈T := by
    have hy₀ := (mem_filter.mp hy).1
    have he : ∃ n : ℕ,y/u^n∉T := by
      simpa only [div_eq_mul_inv,inv_pow] using exit_time (inv_ne_zero hu) hii (ht _ hy₀) T
    exact ⟨Nat.find he,(Nat.find_pos he).mpr (by simpa using hy₀),Nat.find_spec he,
      fun _ hj => not_not.mp (Nat.find_min he hj)⟩
  choose! l hl using h
  exact ⟨l,hl⟩

theorem run_unique {l : ℂ → ℕ} (hu : u≠0)
    (hl : ∀ y∈tips u T,∀ j<l y,y/u^j∈T)
    (hx : x∈tips u T) (hy : y∈tips u T) (hj : j<l x) (h : x/u^j=y/u^n) : j≤n := by
  by_contra! hh
  have he : y*u=x/u^(j-(n+1)) := by
    have hm := (eq_div_iff (pow_ne_zero _ hu)).mp h
    rw [←hm,mul_assoc,←pow_succ,div_mul_eq_mul_div]
    rw [div_eq_div_iff (pow_ne_zero _ hu) (pow_ne_zero _ hu),mul_assoc,←pow_add,
      Nat.add_sub_of_le hh]
  exact (mem_filter.mp hy).2 (he ▸ hl _ hx _ (by omega))

theorem runs (hu : u≠0) (hi : Infinite u) (ht : ∀ y∈T,y≠0) :
    ∃ l : ℂ → ℕ,(∀ y∈tips u T,1≤l y) ∧ (∑ y∈tips u T,l y)≤T.card ∧
      ∀ x∈T,∃ y∈tips u T,∃ j<l y,y=x*u^j := by
  obtain ⟨l,hl⟩ := backwards hu hi ht
  have hb := fun y hy => (hl y hy).2.2
  refine ⟨l,fun _ hy => (hl _ hy).1,?_,?_⟩
  · let W := (tips u T).sigma (fun y => range (l y))
    have hc : W.card=∑ y∈tips u T,l y := by simp [W,card_sigma]
    rw [←hc]
    apply card_le_card_of_injOn (fun w => w.1/u^w.2)
    · intro w hw
      exact hb _ (mem_sigma.mp hw).1 _ (mem_range.mp (mem_sigma.mp hw).2)
    rintro ⟨x,j⟩ hx ⟨y,n⟩ hy he
    obtain ⟨hx,hj⟩ := mem_sigma.mp hx
    obtain ⟨hy,hn⟩ := mem_sigma.mp hy
    change x/u^j=y/u^n at he
    have hjn : j=n := le_antisymm
      (run_unique hu hb hx hy (mem_range.mp hj) he)
      (run_unique hu hb hy hx (mem_range.mp hn) he.symm)
    subst n
    have hxy := (div_left_inj₀ (pow_ne_zero j hu)).mp he
    rw [hxy]
  intro x hx
  obtain ⟨z,hz,hm⟩ := top_hit hu hi ht hx
  refine ⟨_,hz,z,?_,rfl⟩
  by_contra! h
  apply (hl _ hz).2.1
  have he := hm (z-l (x*u^z)) (Nat.sub_le ..)
  rwa [show x*u^z/u^l (x*u^z) = x*u^(z-l (x*u^z)) by
    rw [div_eq_iff (pow_ne_zero _ hu),mul_assoc,←pow_add,Nat.sub_add_cancel h]]

theorem phase_runs (hu : u≠0) (hi : Infinite u) (hf : 0<f) (ht : ∀ y∈T,y≠0) (R : ℕ) :
    ∃ E : Finset ℂ,∃ l : ℂ → ℕ,∃ a : ℂ → ℂ,E.card≤(tips u T).card ∧
      (∀ y∈E,1≤l y) ∧ (∑ y∈E,l y)≤(T.image (·^f)).card ∧
      ∀ x : ℂ,(∀ i≤R,x*u^i∈T) → ∃ y∈E,∃ j<l y,R≤j ∧ ∃ z∈phases f,1/x=(u^j*a y)*z := by
  let U := T.image (·^f)
  have hi' : Infinite (u^f) := by
    intro n hn he
    rw [←pow_mul] at he
    exact hi _ (Nat.mul_pos hf hn) he
  have ht' (y : ℂ) (hy : y∈U) : y≠0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact pow_ne_zero _ (ht _ hx)
  obtain ⟨l,hl,hc,hs⟩ := runs (pow_ne_zero f hu) hi' ht'
  let E := tips (u^f) U
  have hx : ∀ y∈E, ∃ x∈T,x^f=y := fun _ hy => mem_image.mp (mem_filter.mp hy).1
  choose! g hg he using hx
  refine ⟨E,l,fun y => (g y)⁻¹,?_,hl,hc,?_⟩
  · have hh : E⊆(tips u T).image (·^f) := by
      intro y hy
      refine mem_image.mpr ⟨_,mem_filter.mpr ⟨hg y hy,?_⟩,he y hy⟩
      intro hh
      apply (mem_filter.mp hy).2
      rw [←he y hy,←mul_pow]
      exact mem_image_of_mem _ hh
    exact (card_le_card hh).trans card_image_le
  intro x hseq
  have hx : x∈T := by simpa using hseq 0 (Nat.zero_le _)
  obtain ⟨y,hy,j,hj,hyj⟩ := hs _ (mem_image_of_mem (·^f) hx)
  have hn := ht _ (hg _ hy)
  have hn' := ht _ hx
  have hr : R≤j := by
    by_contra! h
    apply (mem_filter.mp hy).2
    rw [hyj,mul_assoc,←pow_succ,pow_right_comm,←mul_pow]
    exact mem_image_of_mem _ (hseq _ h)
  refine ⟨y,hy,j,hj,hr,g y/(x*u^j),?_,?_⟩
  · rw [phase_iff hf,div_pow,mul_pow,he y hy,hyj,pow_right_comm u f j,
      div_self (by positivity)]
  field_simp

end MixedMahler

end ComplexGap

end Directions.Critical
