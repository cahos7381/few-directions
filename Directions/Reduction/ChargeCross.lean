module

public import Directions.Reduction.ChargeSpokes

/-!
# Which of the two open arcs contains a cross-chord?
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

variable {t : ℝ}

theorem apart (hne : d≠e) (hx : x∈arm V o d) (hy : y∈arm V o e) : x≠y := by
  intro h
  subst y
  exact hne ((mem_arm.mp hx).2.2.symm.trans (mem_arm.mp hy).2.2)

theorem separates.loc_ne (hs : separates V t) (ho : o∈V) (hx : x∈arm V o d) :
    loc t o x ≠ 0 := hs.ne (mem_arm.mp hx).1 ho (mem_arm.mp hx).2.1

theorem separates.link (hs : separates V t) (ho : o∈V) (hne : d≠e)
    (hx : x∈arm V o d) (hy : y∈arm V o e) (hz : code (x-y) = z) :
    (chartAt t z - chartAt t d)*loc t o x = (chartAt t z - chartAt t e)*loc t o y := by
  have hxy := apart hne hx hy
  obtain ⟨hx,hxo,hxd⟩ := mem_arm.mp hx
  obtain ⟨hy,hyo,hye⟩ := mem_arm.mp hy
  have h₁ := hs.eval hx hy hxy hz
  have h₂ := hs.eval hx ho hxo hxd
  have h₃ := hs.eval hy ho hyo hye
  simp only [loc,coord_sub,sub_im] at h₁ h₂ h₃ ⊢
  linear_combination h₁ - h₂ + h₃

theorem separates.avoid (hs : separates V t) (ho : o∈V) (hne : d≠e)
    (hx : x∈arm V o d) (hy : y∈arm V o e) (hz : code (x-y) = z) :
    chartAt t z - chartAt t d ≠ 0 := by
  have hh := hs.link ho hne hx hy hz
  have hd : d∈codes V := (mem_arm.mp hx).2.2 ▸
    code_sub_mem (mem_arm.mp hx).1 ho (mem_arm.mp hx).2.1
  have he : e∈codes V := (mem_arm.mp hy).2.2 ▸
    code_sub_mem (mem_arm.mp hy).1 ho (mem_arm.mp hy).2.1
  intro h
  rw [h,zero_mul] at hh
  have hb := (mul_eq_zero.mp hh.symm).resolve_right (hs.loc_ne ho hy)
  exact hne (hs.chart_inj hd he ((sub_eq_zero.mp h).symm.trans (sub_eq_zero.mp hb)))

theorem separates.proportional (hs : separates V t) (ho : o∈V) (hne : d≠e)
    (hx : x∈arm V o d) (hy : y∈arm V o e) (ha : a∈arm V o d) (hb : b∈arm V o e)
    (hz : code (x-y) = code (a-b)) :
    loc t o x * loc t o b = loc t o a * loc t o y := by
  have h₁ := hs.link ho hne hx hy hz
  have h₂ := hs.link ho hne ha hb rfl
  apply mul_left_cancel₀ (hs.avoid ho hne hx hy hz)
  linear_combination loc t o b * h₁ - loc t o y * h₂

theorem separates.sign (hs : separates V t) (ho : o∈V) (hne : d≠e)
    (hx : x∈arm V o d) (hy : y∈arm V o e) (hz : code (x-y) = z) :
    0 < ((chartAt t z - chartAt t d)*(chartAt t z - chartAt t e))*(loc t o x*loc t o y) := by
  rw [mul_mul_mul_comm,← hs.link ho hne hx hy hz,←sq]
  exact sq_pos_of_ne_zero (mul_ne_zero (hs.avoid ho hne hx hy hz) (hs.loc_ne ho hx))

theorem between_aux {a b c p : ℝ} (hab : a < b) (ht : 0 < ((c-a)*(c-b))*p) (hp : p < 0) :
    a < c ∧ c < b := by
  rcases mul_pos_iff.mp ht with h|h
  · exact False.elim (hp.not_ge h.2.le)
  rcases mul_neg_iff.mp h.1 with h'|h' <;> constructor <;> linarith

theorem beyond_aux {a b c p : ℝ} (ht : 0 < ((c-a)*(c-b))*p) (hp : 0 < p) :
    c < a ∨ b < c := by
  rcases mul_pos_iff.mp ht with h|h
  · rcases mul_pos_iff.mp h.1 with h'|h'
    · exact Or.inr (sub_pos.mp h'.2)
    exact Or.inl (sub_neg.mp h'.1)
  exact False.elim (hp.not_ge h.2.le)

end Charge
end Directions
