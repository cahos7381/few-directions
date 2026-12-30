module

public import Addenda.Angles.AngleSieveOffset

/-!
# Removing the common factor from an integer direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
variable {P Q : Finset ℕ} {n m k h a b t l p q N : ℕ}


variable {ι : Type} {v : ι → ℤ}
abbrev Form (ι : Type) := (ι → ℤ) →ₗ[ℤ] ℤ

def coord (i : ι) : Form ι := LinearMap.proj (R:=ℤ) (φ:=fun _ => ℤ) i

theorem positive_form (hv : v≠0) : ∃ f : Form ι,0<f v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i≠0 at hi
  rcases hi.lt_or_gt with h|h
  · exact ⟨-coord i,by rw [LinearMap.neg_apply];exact neg_pos.mpr h⟩
  exact ⟨coord i,h⟩

theorem least_form (hv : v≠0) :
    ∃ f : Form ι,0<f v ∧ ∀ g : Form ι,0<g v → f v≤g v := by
  have h : ∃ n : ℕ, ∃ f : Form ι,0<f v ∧ (f v).toNat=n := by
    obtain ⟨f,hf⟩ := positive_form hv
    exact ⟨_,f,hf,rfl⟩
  obtain ⟨f,hf,he⟩ := Nat.find_spec h
  refine ⟨f,hf,fun g hg => ?_⟩
  have hh := Nat.find_min' h (m:=(g v).toNat) ⟨g,hg,rfl⟩
  omega

theorem content (hv : v≠0) :
    ∃ (d : ℤ) (w : ι → ℤ) (f : Form ι),0<d ∧ v=d • w ∧ f w=1 := by
  obtain ⟨f,hf,h⟩ := least_form hv
  have hd (i : ι) : f v ∣ v i := by
    apply Int.dvd_of_emod_eq_zero
    have hn := Int.emod_nonneg (v i) hf.ne'
    have hl := Int.emod_lt_of_pos (v i) hf
    by_contra he
    let g := coord i - (v i/f v) • f
    have hh : g v=v i%f v := by
      rw [Int.emod_def]
      dsimp only [g,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,coord,LinearMap.proj_apply]
      ring
    exact hl.not_ge (hh ▸ h g (by rw [hh];omega))
  choose w hw using hd
  have he : v=(f v) • w := funext hw
  have ht := congrArg f he
  rw [map_smul,smul_eq_mul] at ht
  exact ⟨_,_,f,hf,he,mul_left_cancel₀ hf.ne' (ht.symm.trans (mul_one _).symm)⟩

end AngleSieve

end Directions
