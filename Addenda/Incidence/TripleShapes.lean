module

public import Addenda.Incidence.TripleTriangle

/-!
# Recovering the two one-parameter quadrangle families
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark} {f g : ℂ}

variable {l' : ℂ → ℂ}

theorem solve_mixed (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hx : ‖x‖ = 1) (hp : ‖p‖ = 1)
    (he : p*a+p*b+x*a*b = 0) : p/x+a+b = 0 ∧ a*b = (p/x)^2 := by
  have h₁ := triangle_prod (a := x*a*b) (b := p*a) (c := p*b)
    (by simp [hx,ha,hb]) (by simp [hp,ha]) (by simp [hp,hb])
    (by linear_combination he)
  have hn := unit_ne hx
  have hq := unit_ne hp
  have h₂ : a*b = (p/x)^2 := by
    rw [div_pow,eq_div_iff (pow_ne_zero _ hn)]
    apply mul_right_cancel₀ (mul_ne_zero (unit_ne ha) (unit_ne hb))
    linear_combination -h₁
  refine ⟨?_,h₂⟩
  apply mul_left_cancel₀ hq
  have h₃ : x*(p/x)^2 = p*(p/x) := by field_simp
  linear_combination he - x*h₂ - h₃

namespace Scene

variable (q : Scene O A X u h)
include q

theorem shape (hx : x ∈ X) (hp : pivot X (code u) x)
    (ht : transversal (X.erase x) (code u) (productOf X) l') :
    (∃ a ∈ X, X = first (code u) a) ∨ X = second (code u) x := by
  obtain ⟨g,hg,hc⟩ := majority (by rw [card_erase_of_mem hx,q.size]) ht (q.reduce hx hp)
  obtain ⟨a,b,c,he,hab,hac,hbc,hd⟩ := reorder (by rw [card_erase_of_mem hx,q.size]) hg hc
  have hX : X = {x,a,b,c} := by rw [←he,insert_erase hx]
  have ha : a ∈ X := by rw [hX];simp
  have hb : b ∈ X := by rw [hX];simp
  have hh : c ∈ X := by rw [hX];simp
  have hprod : productOf X = x*(a*(b*c)) := by
    rw [erase_prod hx,he,productOf];simp [hab,hac,hbc]
  have hr := (pivot_eq (q.nz hx)).mp hp
  rw [hprod] at hr
  have hu (t) (ht : t ∈ X) := roots_unit q.pos (q.poly ht)
  have hn := q.nz hx
  have hz := q.code_nz
  rcases hd with hd|hd
  · left
    have h₁ : a+b+c = 0 := by
      apply mul_left_cancel₀ hz
      linear_combination hd
    have h₂ := triangle_prod (hu _ ha) (hu _ hb) (hu _ hh) h₁
    have h₃ : x = spin (code u) a := by
      rw [spin,eq_div_iff hz]
      apply mul_left_cancel₀ hn
      linear_combination hr - x*a*h₂
    refine ⟨a,ha,?_⟩
    rw [first,←h₃,triangle,←companions h₁ h₂,hX]
  right
  have h₀ : productOf X/c = x*a*b := by
    rw [hprod,div_eq_iff (q.nz hh)];ring
  rw [h₀] at hd
  obtain ⟨h₁,h₂⟩ := solve_mixed (hu _ ha) (hu _ hb) (hu _ hx) (roots_unit q.pos q.old) hd
  have h₃ : c = spin (code u) x := by
    have h₄ : a*b*x^2 = (code u)^2 := by
      rw [h₂,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    rw [spin,eq_div_iff hz]
    apply mul_left_cancel₀ hz
    apply mul_left_cancel₀ hn
    linear_combination x^2*hr - x*c*h₄
  rw [second,←h₃,←companions h₁ h₂,hX]
  ext z;simp;tauto

end Scene


theorem Scene.classify (q : Scene O A X u h) :
    small X (code u) 210 ∨ small X (code u) 60 ∨
    (∃ a ∈ X, X = first (code u) a) ∨ (∃ x ∈ X, X = second (code u) x) := by
  by_cases ht : ∀ x ∈ X, ¬pivot X (code u) x
  · exact Or.inl (q.small_four ht)
  push Not at ht
  obtain ⟨x,hx,hp⟩ := ht
  rcases (q.three hx hp).dichotomy with h|⟨_,h⟩
  · exact Or.inr (Or.inl (q.small_three hx hp h))
  exact Or.inr (Or.inr ((q.shape hx hp h).imp_right (fun e => ⟨x,hx,e⟩)))

end Triple

end Trace

end Directions
