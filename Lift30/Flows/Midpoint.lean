module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Uniform local midpoint identities on a real segment

Only boundedness is needed. Doubling the step extends an identity to the
entire segment. Doubling the error toward an endpoint proves affineness.
-/

@[expose] public section

namespace Lift30

private theorem dyadic_large {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ n : ℕ, b < 2^n*a := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b/a) (show (1 : ℝ) < 2 by norm_num)
  exact ⟨n, (div_lt_iff₀ ha).mp hn⟩

theorem abs_midpoint_le {x u R : ℝ} (hp : |x+u| ≤ R) (hm : |x-u| ≤ R) :
    |x| ≤ R := by
  rw [abs_le] at *
  constructor <;> linarith

/-- Midpoint identity with a uniform positive range of steps implies the
unrestricted midpoint identity on the same closed segment. -/
theorem midpoint_extend (f : ℝ → ℝ) {R δ : ℝ} (hd : 0 < δ)
    (h : ∀ x u, |x+u| ≤ R → |x-u| ≤ R → |u| ≤ δ →
      f (x+u) + f (x-u) = 2*f x)
    (x u : ℝ) (hp : |x+u| ≤ R) (hm : |x-u| ≤ R) :
    f (x+u) + f (x-u) = 2*f x := by
  obtain ⟨n, hn⟩ := dyadic_large hd |u|
  induction n generalizing x u with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact h x u hp hm hn.le
  | succ n ih =>
    have hx := abs_midpoint_le hp hm
    have hh : |u/2| < 2^n*δ := by
      rw [pow_succ] at hn
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h1 : |x+u/2| ≤ R := by
      rw [abs_le] at *
      constructor <;> linarith
    have h2 : |x-u/2| ≤ R := by
      rw [abs_le] at *
      constructor <;> linarith
    have h3 : x+u/2+u/2 = x+u := by ring
    have h4 : x-u/2-u/2 = x-u := by ring
    have h5 : x+u/2-u/2 = x := by ring
    have h6 : x-u/2+u/2 = x := by ring
    have h7 := ih (x+u/2) (u/2) (h3.symm ▸ hp) (h5.symm ▸ hx) hh
    have h8 := ih (x-u/2) (u/2) (h6.symm ▸ hx) (h4.symm ▸ hm) hh
    rw [h3, h5] at h7
    rw [h4, h6] at h8
    linarith only [h7, h8, ih x (u/2) h1 h2 hh]

/-- A bounded midpoint solution vanishing at both endpoints is zero. -/
theorem midpoint_zero (f : ℝ → ℝ) {R M : ℝ}
    (h : ∀ x u, |x+u| ≤ R → |x-u| ≤ R → f (x+u) + f (x-u) = 2*f x)
    (hb : ∀ x, |x| ≤ R → |f x| ≤ M)
    (hl : f (-R) = 0) (hr : f R = 0) (x : ℝ) (hx : |x| ≤ R) : f x = 0 := by
  have hR := (abs_nonneg x).trans hx
  have hR' : |R| ≤ R := (abs_of_nonneg hR).le
  have step : ∀ y, |y| ≤ R → ∃ z, |z| ≤ R ∧ f z = 2*f y := by
    intro y hy
    rw [abs_le] at hy
    rcases le_total y 0 with hneg | hpos
    · have hz : |2*y+R| ≤ R := by rw [abs_le]; constructor <;> linarith
      refine ⟨2*y+R, hz, ?_⟩
      have h1 : y+(y+R) = 2*y+R := by ring
      have h2 : y-(y+R) = -R := by ring
      have he := h y (y+R) (by rw [h1]; exact hz) (by rw [h2, abs_neg]; exact hR')
      rwa [h1, h2, hl, add_zero] at he
    · have hz : |2*y-R| ≤ R := by rw [abs_le]; constructor <;> linarith
      refine ⟨2*y-R, hz, ?_⟩
      have h1 : y+(y-R) = 2*y-R := by ring
      have h2 : y-(y-R) = R := by ring
      have he := h y (y-R) (by rw [h1]; exact hz) (by rw [h2]; exact hR')
      rwa [h1, h2, hr, add_zero] at he
  have hpow : ∀ n : ℕ, ∀ y, |y| ≤ R → 2^n * |f y| ≤ M := by
    intro n
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      intro y hy
      obtain ⟨z, hz, he⟩ := step y hy
      have hz' := ih z hz
      rwa [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), ← mul_assoc, ← pow_succ] at hz'
  by_contra hn
  obtain ⟨n, hn'⟩ := dyadic_large (abs_pos.mpr hn) M
  exact hn'.not_ge (hpow n x hx)

/-- The local midpoint criterion for affineness, without measurability. -/
theorem affine_of_local_midpoint (f : ℝ → ℝ) {R δ M : ℝ} (hR : 0 < R) (hd : 0 < δ)
    (hb : ∀ x, |x| ≤ R → |f x| ≤ M)
    (h : ∀ x u, |x+u| ≤ R → |x-u| ≤ R → |u| ≤ δ →
      f (x+u) + f (x-u) = 2*f x) :
    ∃ p : ℝ, ∀ x, |x| ≤ R → f x = f 0 + p*x := by
  let p := (f R - f (-R)) / (2*R)
  let q := (f R + f (-R)) / 2
  let g := fun x => f x - p*x - q
  have hg : ∀ x, |x| ≤ R → g x = 0 := by
    apply midpoint_zero g (M := M + |p| * R + |q|)
    · intro x u hp hm
      dsimp [g]
      linarith only [midpoint_extend f hd h x u hp hm]
    · intro x hx
      calc
        |g x| ≤ |f x - p*x| + |q| := abs_sub _ _
        _ ≤ |f x| + |p*x| + |q| := add_le_add_left (abs_sub _ _) _
        _ ≤ M + |p| * R + |q| := by
          rw [abs_mul]
          exact add_le_add_left (add_le_add (hb x hx) (mul_le_mul_of_nonneg_left hx
            (abs_nonneg p))) _
    · dsimp [g,p,q]
      field_simp
      ring
    · dsimp [g,p,q]
      field_simp
      ring
  refine ⟨p, fun x hx => ?_⟩
  have hz := hg 0 (by rw [abs_zero]; exact hR.le)
  have hx' := hg x hx
  dsimp [g] at hz hx'
  linarith only [hz, hx']

end Lift30
