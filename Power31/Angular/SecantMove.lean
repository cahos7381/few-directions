/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.Quantile

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- A slope bound restricted to a physical interval. -/
def Controlled (I : ℝ → Prop) (P : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, I x → I y → x < y → |P y - P x| ≤ D*(y-x)

def sec (P : ℝ → ℝ) (x y : ℝ) := (P y - P x) / (y-x)

variable {I : ℝ → Prop} {P Q : ℝ → ℝ} {a b c d x y D ε : ℝ}

theorem Controlled.both (h : Controlled I P D) (hx : I x) (hy : I y) :
    |P y - P x| ≤ D*|y-x| := by
  rcases lt_trichotomy x y with hh|hh|hh
  · rw [abs_of_pos (sub_pos.mpr hh)]
    exact h hx hy hh
  · simp [hh]
  rw [abs_sub_comm,abs_sub_comm y x,abs_of_pos (sub_pos.mpr hh)]
  exact h hy hx hh

theorem Controlled.bound (h : Controlled I P D) (hx : I x) (hy : I y) (hxy : x < y) :
    |sec P x y| ≤ D := by
  rw [sec,abs_div,abs_of_pos (sub_pos.mpr hxy),div_le_iff₀ (sub_pos.mpr hxy)]
  exact h hx hy hxy

theorem sec_mul (P : ℝ → ℝ) (h : x < y) : sec P x y * (y-x) = P y - P x :=
  div_mul_cancel₀ _ (sub_pos.mpr h).ne'

theorem Controlled.move (h : Controlled I P D) (hD : 0 ≤ D)
    (ha : I a) (hb : I b) (hc : I c) (hd : I d) (hab : a < b) (hcd : c < d)
    (hac : |a-c| ≤ ε) (hbd : |b-d| ≤ ε) :
    |sec P a b - sec P c d| ≤ 4*D*ε/(b-a) := by
  have h₁ := (h.both hc ha).trans (mul_le_mul_of_nonneg_left hac hD)
  have h₂ := (h.both hd hb).trans (mul_le_mul_of_nonneg_left hbd hD)
  have h₃ : |sec P c d * (a-c)| ≤ D*ε := by
    rw [abs_mul];exact mul_le_mul (h.bound hc hd hcd) hac (abs_nonneg _) hD
  have h₄ : |sec P c d * (b-d)| ≤ D*ε := by
    rw [abs_mul];exact mul_le_mul (h.bound hc hd hcd) hbd (abs_nonneg _) hD
  rw [le_div_iff₀ (sub_pos.mpr hab),←abs_of_pos (sub_pos.mpr hab),←abs_mul,abs_le]
  have h₅ := sec_mul P hab
  have h₆ := sec_mul P hcd
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp h₄,h₅,h₆]

/-- On atom-free pieces only the one-sided CDFs are needed.
An induction glues the estimates, with no loss at breakpoints. -/
theorem controlled_finite (S : Finset ℝ) (I : ℝ → Prop) (P : ℝ → ℝ) (D : ℝ)
    (hI : ∀ {x y z}, I x → I y → x ≤ z → z ≤ y → I z)
    (h : ∀ x y : ℝ, I x → I y → x < y →
      (∀ z ∈ S, z ≤ x ∨ y ≤ z) → |P y-P x| ≤ D*(y-x)) :
    Controlled I P D := by
  intro x y hx hy hxy
  suffices hh : ∀ (F : Finset ℝ) (a b : ℝ), I a → I b → a < b →
      (∀ z ∈ S, z ∈ F ∨ z ≤ a ∨ b ≤ z) → |P b - P a| ≤ D*(b-a) by
    exact hh S x y hx hy hxy (fun z hz => Or.inl hz)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro a b ha hb hab hs
    apply h a b ha hb hab
    intro z hz
    exact (hs z hz).resolve_left (notMem_empty _)
  | @insert z F _ ih =>
    intro a b ha hb hab hs
    by_cases hz : a < z ∧ z < b
    · have hh := hI ha hb hz.1.le hz.2.le
      have hl := ih a z ha hh hz.1 (by
        intro u hu
        specialize hs u hu
        rw [mem_insert] at hs
        rcases hs with (e|hm)|hl|hr
        · exact Or.inr (Or.inr e.ge)
        · exact Or.inl hm
        · exact Or.inr (Or.inl hl)
        exact Or.inr (Or.inr (hz.2.le.trans hr)))
      have hr := ih z b hh hb hz.2 (by
        intro u hu
        specialize hs u hu
        rw [mem_insert] at hs
        rcases hs with (e|hm)|hl|hr
        · exact Or.inr (Or.inl e.le)
        · exact Or.inl hm
        · exact Or.inr (Or.inl (hl.trans hz.1.le))
        exact Or.inr (Or.inr hr))
      exact (abs_sub_le (P b) (P z) (P a)).trans (by linarith only [hl,hr])
    apply ih a b ha hb hab
    intro u hu
    specialize hs u hu
    rw [mem_insert] at hs
    rcases hs with (e|hm)|hv
    · subst u
      rcases le_or_gt z a with he|he
      · exact Or.inr (Or.inl he)
      exact Or.inr (Or.inr (le_of_not_gt fun hw => hz ⟨he,hw⟩))
    · exact Or.inl hm
    exact Or.inr hv

/-- A quadratic primitive of the affine function u+v·t. -/
def quad (u v t : ℝ) := u*t + v*t^2/2

theorem sec_quad (u v : ℝ) (h : x < y) : sec (quad u v) x y = u + v*((x+y)/2) := by
  rw [sec,div_eq_iff (sub_pos.mpr h).ne']
  unfold quad
  ring

theorem sec_sub (P Q : ℝ → ℝ) (x y : ℝ) :
    sec (fun t => P t - Q t) x y = sec P x y - sec Q x y := by
  unfold sec
  ring

end Directions.BandGap.Lift.Polar
