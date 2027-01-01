/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalModelCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A direction cover for a symmetric model and its two-axis specialization. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def Middle (A : Finset ℝ) (x : ℝ) := x = 0 ∨ x ∈ A ∨ -x ∈ A

theorem Middle.neg (hx : Middle A x) : Middle A (-x) := by
  simp only [Middle,neg_eq_zero,neg_neg] at *
  tauto

theorem model_cases (hp : p ∈ model A Q) :
    (∃ x : ℝ, Middle A x ∧ p = x • (1:ℂ)) ∨ p ∈ Q ∨ -p ∈ Q := by
  rcases mem_model.mp hp with rfl|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|h
  · exact Or.inl ⟨0,Or.inl rfl,(zero_smul ..).symm⟩
  · exact Or.inl ⟨_,Or.inr (Or.inl hx),rfl⟩
  · exact Or.inl ⟨-x,Or.inr (Or.inr (by rwa [neg_neg])),by rw [neg_smul,smul_neg]⟩
  exact Or.inr h

theorem angle_swap (z w : ℂ) : angle (w-z) = angle (z-w) := by
  rw [←neg_sub z w]
  simp only [angle,neg_re,neg_im,neg_div_neg_eq]

theorem model_angles
    (hh : ∀ z ∈ Q, ∀ w ∈ Q, z.im ≠ w.im → angle (z-w) ∈ D)
    (hs : ∀ z ∈ Q, ∀ w ∈ Q, angle (z+w) ∈ D)
    (hm : ∀ z ∈ Q, ∀ x : ℝ, Middle A x → angle (z - x • (1:ℂ)) ∈ D) :
    angles (model A Q) ⊆ D := by
  have up (z : ℂ) (hz : z ∈ Q) (w : ℂ) (hw : w ∈ model A Q) (hn : z.im ≠ w.im) :
      angle (z-w) ∈ D := by
    rcases model_cases hw with ⟨x,hx,rfl⟩|he|he
    · exact hm z hz x hx
    · exact hh z hz w he hn
    exact hs z hz (-w) he
  have down (z : ℂ) (hz : -z ∈ Q) (w : ℂ) (hw : w ∈ model A Q) (hn : z.im ≠ w.im) :
      angle (z-w) ∈ D := by
    have he := up _ hz _ (neg_doubled hw) (by simpa using hn)
    rw [neg_sub_neg,angle_swap] at he
    exact he
  intro t ht
  obtain ⟨z,hz,w,hw,hn,rfl⟩ := mem_angles.mp ht
  rcases model_cases hz with ⟨x,_,rfl⟩|he|he
  · rw [angle_swap]
    rcases model_cases hw with ⟨y,_,rfl⟩|he|he
    · simp at hn
    · exact up w he _ hz hn.symm
    exact down w he _ hz hn.symm
  · exact up z he w hw hn
  exact down z he w hw hn

def symmetricSlopes (E : Finset ℝ) := insert 0 (E ∪ E.image Neg.neg)

theorem axes_angles (hr : ∀ x ∈ A, ∀ y ∈ B, x/y ∈ E) :
    angles (axesModel A B) ⊆ symmetricSlopes E := by
  have hz : 0 ∈ symmetricSlopes E := mem_insert_self ..
  apply model_angles
  · intro z hz' w hw _
    obtain ⟨x,hx,rfl⟩ := mem_shaft.mp hz'
    obtain ⟨y,hy,rfl⟩ := mem_shaft.mp hw
    simpa [angle] using hz
  · intro z hz' w hw
    obtain ⟨x,hx,rfl⟩ := mem_shaft.mp hz'
    obtain ⟨y,hy,rfl⟩ := mem_shaft.mp hw
    simpa [angle] using hz
  intro z hz' x hx
  obtain ⟨y,hy,rfl⟩ := mem_shaft.mp hz'
  simp [angle,symmetricSlopes,neg_div]
  rcases hx with he|he|he
  · simp [he]
  · exact Or.inr (Or.inr (hr _ he _ hy))
  exact Or.inr (Or.inl (by rw [←neg_div]; exact hr _ he _ hy))

theorem axes_critical (hA : Pos A) (hB : Pos B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hr : ∀ x ∈ A, ∀ y ∈ B, x/y ∈ E) (he : E.card + 1 ≤ A.card + B.card) :
    Critical (axesModel A B) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨?_,?_,?_⟩
  · apply model_noncol (arm_mem _ hx) (outer_mem _ (mem_shaft.mpr ⟨_,hy,rfl⟩)) (origin_model ..)
    simpa [det] using mul_ne_zero (hA _ hx).ne' (hB _ hy).ne'
  · exact ⟨_,axes_card hA hB⟩
  have hc := angles_upper (axesModel A B)
  have ht := card_le_card (axes_angles hr)
  have hs : (symmetricSlopes E).card ≤ E.card + E.card + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add_left card_image_le _)) _)
  rw [axes_card hA hB]
  omega

end Directions.Critical
