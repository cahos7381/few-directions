module

public import Addenda.Configurations.OrderFix

/-!
# The two possible relative orders for real observations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

/-- In the threefold case a single three-term identity remains. -/
def triangle (p q x y : ℂ) : Prop := (p+q*(x*y))*x = -y^2

theorem real_norm (hr : conj p = p) (hs : conj q = q)
    (hd : p^2 ≠ q^2) : ‖p‖ ≠ ‖q‖ := by
  intro he
  apply hd
  have h := mul_conj p
  rw [hr,Complex.normSq_eq_norm_sq,he,←Complex.normSq_eq_norm_sq,←mul_conj,hs] at h
  rwa [sq,sq]

theorem links (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1)
    (hq : q ≠ 0) (ho : ‖q‖ ≠ 1) (hd : ‖p‖ ≠ ‖q‖)
    (hb : Balanced u v (u*conj v) (-q*x) (p*y) (x*conj y)) (hne : conj u ≠ u) :
    v = conj u ∧ u*conj v = conj u ∧ u^3 = 1 := by
  have hn := mul_ne_zero (neg_ne_zero.mpr hq) (unit_ne hx)
  have ha := hb.link hne hn (by simpa only [norm_mul,norm_neg,hx,norm_conj,hy,mul_one] using ho)
  have hc := hb.perm.link hne hn (by simpa only [norm_mul,norm_neg,hx,hy,mul_one] using Ne.symm hd)
  have hto : u ≠ 1 := by rintro rfl;exact hne (map_one _)
  have hz : v ≠ 1 := by
    intro hv
    rw [hv,map_one] at ha
    exact hto (ha.elim Eq.symm Eq.symm)
  have h₁ : v = conj u := by
    rcases ha with rfl | he
    · rw [unit_conj hu,map_one] at hc
      exact (hto (hc.elim Eq.symm Eq.symm)).elim
    rw [←he,conj_conj]
  have h₂ : u*conj v = conj u := by
    rcases hc with he|he
    · have hv := mul_left_cancel₀ (unit_ne hu) (he.trans (mul_one u).symm)
      apply False.elim
      exact hz (by rw [←conj_conj v,hv,map_one])
    exact ((congrArg conj he).symm.trans (conj_conj _)).symm
  refine ⟨h₁,h₂,?_⟩
  rw [h₁,conj_conj] at h₂
  rw [show 3 = 1+2 by rfl,pow_add,pow_one,pow_two,h₂,unit_conj hu]

theorem nonreal (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1)
    (hq : q ≠ 0) (ho : ‖q‖ ≠ 1) (hd : ‖p‖ ≠ ‖q‖) (hr : conj p = p)
    (hb : Balanced u v (u*conj v) (-q*x) (p*y) (x*conj y)) (hne : conj u ≠ u) :
    u^3 = 1 ∧ v^3 = 1 ∧ triangle p q x y := by
  obtain ⟨h₁,h₂,h₃⟩ := links hx hy hu hq ho hd hb hne
  refine ⟨h₃,by rw [h₁,←map_pow,h₃,map_one],?_⟩
  have he := hb u
  rw [h₂,h₁] at he
  simp only [weight,hne,conj_conj,ite_true,ite_false,sub_zero,zero_sub,
    map_mul,hr] at he
  unfold triangle
  linear_combination -x*y*he - y^2*unit_conj hx - p*x*unit_conj hy


theorem sign_of_real (hx : ‖x‖ = 1) (hr : conj x = x) : Sign x := by
  have h := unit_conj hx
  rw [hr,←sq,←one_pow (M := ℂ) 2] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem even_pow (hx : ‖x‖ = 1) (hr : conj x = x) (hd : 2 ∣ d) : x^d = 1 := by
  have h := unit_conj hx
  obtain ⟨k,rfl⟩ := hd
  rw [hr,←sq] at h
  rw [pow_mul,h,one_pow]

theorem realEq.swap (h : realEq p q x y) : realEq q p y x := by
  unfold realEq at *
  linear_combination -h

theorem realEq.axis (h : realEq p q x y) (hy : ‖y‖ = 1)
    (ho : ‖q‖ ≠ 1) (hr : conj y = y) : conj x = x := by
  rw [realEq,hr] at h
  have hne : y ≠ q := fun e => ho (e ▸ hy)
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination -h

theorem realEq.diag (h : realEq p q x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : p^2 ≠ q^2) (he : x*conj y = conj x*y) : conj x = x := by
  have he' : x^2 = y^2 := by
    linear_combination x*y*he + y^2*unit_conj hx - x^2*unit_conj hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with rfl | he'
  · unfold realEq at h
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr (fun he => hd (congrArg (·^2) he)))
    linear_combination -h
  have hn : p+q ≠ 0 := fun hz => hd (sq_eq_sq_iff_eq_or_eq_neg.mpr
    (Or.inr (add_eq_zero_iff_eq_neg.mp hz)))
  rw [realEq,he',map_neg] at h
  rw [he',map_neg]
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hn
  linear_combination h

theorem sign_case (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : conj p = p) (hs : conj q = q) (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1)
    (hd : p^2 ≠ q^2) (he : realEq p q x y) (hev : 2 ∣ d)
    (hb : Balanced (x^d) (y^d) (x^d*conj (y^d)) (-q*x) (p*y) (x*conj y))
    (hu : Sign (x^d)) (hv : Sign (y^d)) : x^d = 1 ∧ y^d = 1 := by
  have hh := hb 1
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact ⟨hu,hv⟩
  all_goals
    rw [hu,hv] at hh
    norm_num [weight,hr,hs] at hh
  · have hh' : conj x = x := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ hq
      linear_combination hh
    exact ⟨hu,even_pow hy (he.swap.axis hx ho hh') hev⟩
  · have hh' : conj y = y := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ hp
      linear_combination -hh
    exact ⟨even_pow hx (he.axis hy ho' hh') hev,hv⟩
  have hh' := he.diag hx hy hd (sub_eq_zero.mp hh)
  exact ⟨even_pow hx hh' hev,even_pow hy (he.swap.axis hx ho hh') hev⟩

end Conductor

end Directions
