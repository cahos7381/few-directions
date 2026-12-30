module

public import Addenda.Angles.AngleSieveScale

/-!
# An integer functional controlling simultaneous subtraction from every open face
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

def accepts (S : Finset (Fin n → ℤ)) (Y : Fin n → ℤ) :=
  ∀ p∈S,0≤up p ⬝ᵥ up Y

def controls (S : Finset (Fin n → ℤ)) (X q : Fin n → ℤ) (D : ℤ) :=
  0<D ∧ up q ⬝ᵥ up X≤(n:ℝ)*D ∧ ∀ Y : Fin n → ℤ, accepts S Y →
    0≤up q ⬝ᵥ up Y ∧ (up q ⬝ᵥ up Y<D → ∀ p∈S,0<up p ⬝ᵥ up X →
      up p ⬝ᵥ up Y<up p ⬝ᵥ up X)

theorem gauge (hd : detects S up) (hx : accepts S X) :
    ∃ (q : Fin n → ℤ) (D : ℤ),controls S X q D := by
  obtain ⟨D,c,hD,hc⟩ := clear_margins S X
  let R := fun p : Fin n → ℤ => up (c p • p)
  have hR (p) (y : Fin n → ℝ) : R p ⬝ᵥ y=(c p:ℝ)*(up p ⬝ᵥ y) := by
    rw [show R p= _ from up_scale _ _,smul_dotProduct,smul_eq_mul]
  have hd' : detects S R := by
    intro y hy
    obtain ⟨p,hp,h⟩ := hd y hy
    exact ⟨p,hp,by rw [hR]; exact mul_ne_zero (hc p hp).1.ne' h⟩
  obtain ⟨g,hg,hm⟩ := maximum_volume hd'
  refine ⟨∑ i,c (g i) • g i,D,hD,?_,?_⟩
  · rw [up_total,sum_dotProduct]
    have hw : (n:ℝ)*D=∑ _ : Fin n,(D:ℝ) := by simp
    rw [hw]
    apply Finset.sum_le_sum
    intro i _
    change R (g i) ⬝ᵥ up X ≤ _
    rw [hR]
    rcases (hx _ (hg i)).eq_or_lt with h|h
    · rw [←h,mul_zero];exact_mod_cast hD.le
    exact ((hc _ (hg i)).2 h).le
  intro Y hy
  have hb (p) (hp : p∈S) : 0≤R p ⬝ᵥ up Y := by
    rw [hR]
    exact mul_nonneg (hc p hp).1.le (hy p hp)
  rw [up_total,sum_dotProduct]
  refine ⟨sum_nonneg fun i _ => hb _ (hg i),?_⟩
  intro h p hp he
  have hh := (hm _ hb p hp).trans_lt h
  rw [hR,←(hc p hp).2 he] at hh
  exact lt_of_mul_lt_mul_left hh (hc p hp).1.le

end AngleSieve

end Directions
