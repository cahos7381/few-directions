module

public import Addenda.Angles.AngleSieveVolume

/-!
# Clearing the positive margins of a finite integral cone
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
open Matrix
variable {X Y p : Fin n → ℤ} {D : ℤ} {S : Finset (Fin n → ℤ)}

theorem dot_up (p X : Fin n → ℤ) : up p ⬝ᵥ up X=((p ⬝ᵥ X : ℤ):ℝ) := by
  simp only [dotProduct,up,Int.cast_sum,Int.cast_mul]

theorem up_scale (c : ℤ) (p : Fin n → ℤ) : up (c • p)=(c:ℝ) • up p := by
  ext; simp [up]

theorem up_total (g : Fin n → Fin n → ℤ) : up (∑ i,g i)=∑ i,up (g i) := by
  ext; simp [up,Finset.sum_apply]

theorem clear_margins (S : Finset (Fin n → ℤ)) (X : Fin n → ℤ) :
    ∃ (D : ℤ) (c : (Fin n → ℤ) → ℤ),0<D ∧
      ∀ p∈S,0<(c p:ℝ) ∧ (0<up p ⬝ᵥ up X → (c p:ℝ)*(up p ⬝ᵥ up X)=D) := by
  let e (p : Fin n → ℤ) := max 1 (p ⬝ᵥ X)
  let D := ∏ p∈S,e p
  have he (p) : 0<e p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd : 0<D := Finset.prod_pos fun p _ => he p
  refine ⟨D,fun p => D / e p,hd,fun p hp => ?_⟩
  have hm : e p∣D := dvd_prod_of_mem e hp
  refine ⟨by exact_mod_cast Int.ediv_pos_of_pos_of_dvd hd (he p).le hm,?_⟩
  rw [dot_up]
  intro h
  have hh : 0<p ⬝ᵥ X := by exact_mod_cast h
  have hu : p ⬝ᵥ X=e p := (max_eq_right (by omega : 1≤p ⬝ᵥ X)).symm
  rw [hu,←Int.cast_mul,Int.ediv_mul_cancel hm]

end AngleSieve

end Directions
