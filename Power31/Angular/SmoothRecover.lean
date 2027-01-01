/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SmoothRange

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Undoing smoothing inside the fine enclosing interval
-/

variable {a b n m i j t c u v w k l z y C A B N M : ℕ} {f : ℕ → ℝ}
  {p q d e g α β ρ H δ D : ℝ} {R : ℝ → ℝ} {T : Table} {P : Finset ℂ}

namespace Smooth


structure Control (T : Table) (a n : ℕ) (D : ℝ) (R : ℝ → ℝ) : Prop where
  bounded : ∀ s, 0 ≤ R s ∧ R s ≤ 1
  second : ∀ s d : ℝ, 0 ≤ d → d ≤ 1/2^32 → 1/3 ≤ s-d → s+d ≤ 2/3 →
    |R (s-d)-2*R s+R (s+d)| ≤ 1/(1000*2^32)*flat T.f a n + D*T.E a n
  restore : ∀ b m i : ℕ, Inside a n b m → b ≤ i → i ≤ b+m →
    rel T.f a n (T.f b) < rel T.f a n (T.f i)-radius →
    rel T.f a n (T.f i)+radius < rel T.f a n (T.f (b+m)) →
    |R (rel T.f a n (T.f i))-((i:ℝ)-a)/n| ≤ 2*(m/(n:ℝ))*flat T.f b m + 8*T.E a n

theorem rel_mono (hf : Monotone f) (a n : ℕ) (h : i ≤ j) :
    rel f a n (f i) ≤ rel f a n (f j) :=
  div_le_div_of_nonneg_right (sub_le_sub (hf h) le_rfl)
    (sub_nonneg.mpr (hf (Nat.le_add_right a n)))

theorem Middle.positive (h : Middle a n b m w) (hf : Monotone f)
    (hh : flat f a n ≤ radius) : f b < f (b+m) := by
  refine (hf (Nat.le_add_right _ _)).lt_of_ne ?_
  intro he
  have hh' := (h.central hh).1
  rw [he] at hh'
  exact lt_irrefl _ hh'

theorem Middle.affine (h : Middle a n b m w) (hf : flat T.f a n ≤ radius)
    (hc : Control T a n D R) :
    ∃ p q : ℝ, ∀ t, b ≤ t → t ≤ b+m →
      |R (rel T.f a n (T.f t))-(p*rel T.f a n (T.f t)+q)| ≤
        1/(1000*2^32)*flat T.f a n + D*T.E a n := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.central hf
  obtain ⟨p,q,hp⟩ := second_affine h₁ h₂ h₃ h₄ hc.bounded hc.second
  exact ⟨p,q,fun t ht ht' => hp _ (rel_mono T.mono a n ht) (rel_mono T.mono a n ht')⟩

theorem Middle.restored (h : Middle a n ((j-4)*(K*w)) m w)
    (hf : flat T.f a n ≤ radius) (hc : Control T a n D R)
    (hm : ∀ y ∈ bar ((j-4)*K) (9*K), nine T.f w y ≤ g)
    (ht : (j-4)*(K*w) ≤ t) (ht' : t ≤ (j-4)*(K*w)+m) :
    |R (rel T.f a n (T.f t))-((t:ℝ)-a)/n| ≤
      2*(1/(2^32*2^20))*g + 8*T.E a n := by
  obtain ⟨y,hy,hi,h₁,h₂⟩ := h.child ht ht'
  have hleft := hi.left
  have hright := hi.right
  have hl := h.margin hf hleft h₁ (by omega)
  have hr := h.margin hf (by omega : a ≤ t) h₂ hright
  have he := hc.restore _ _ _ hi (by omega : (y-4)*w ≤ t) (by omega)
    (by linarith only [hl]) hr
  rw [h.small_scale] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (hm y hy) (by positivity))
    le_rfl)

theorem Middle.recover (h : Middle a n ((j-4)*(K*w)) m w)
    (hf : flat T.f a n ≤ radius) (hc : Control T a n D R)
    (hm : ∀ y ∈ bar ((j-4)*K) (9*K), nine T.f w y ≤ g) :
    flat T.f ((j-4)*(K*w)) m ≤ 4*2^32*
      (1/(1000*2^32)*flat T.f a n + D*T.E a n +
       (2*(1/(2^32*2^20))*g + 8*T.E a n)) := by
  obtain ⟨p,q,hpq⟩ := h.affine hf hc
  rw [show (4:ℝ)*2^32=4*((n:ℝ)/m) by rw [h.multiplier]]
  refine flat_of_affine (a:=a) (p:=p) (q:=q) T.mono h.parent_pos h.mid_pos
    (h.positive T.mono hf) ?_
  intro t ht ht'
  have hr := h.restored hf hc hm ht ht'
  have hh := hpq t ht ht'
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans (add_le_add hh hr)

def finePrice (D : ℝ) := 3*(4*(2:ℝ)^32*(D+8))^2

theorem finePrice_nonneg (D : ℝ) : 0 ≤ finePrice D := by unfold finePrice;positivity

theorem recover_square {x y z u : ℝ} (hz : 0 ≤ z)
    (h : z ≤ 4*2^32*(1/(1000*2^32)*x + D*u + (2*(1/(2^32*2^20))*y + 8*u))) :
    z^2 ≤ 1/100*x^2 + 1/(1000*2^20)*y^2 + finePrice D*u^2 := by
  have h₁ (r s t : ℝ) : (r+s+t)^2 ≤ 3*r^2+3*s^2+3*t^2 := by
    linarith only [sq_nonneg (r-s),sq_nonneg (s-t),sq_nonneg (t-r)]
  have h₂ := h₁ (x/250) (8*y/2^20) (4*2^32*(D+8)*u)
  unfold finePrice
  linarith only [pow_le_pow_left₀ hz h 2,h₂,sq_nonneg x,sq_nonneg y]

theorem improved (hw : 0 < w) (hi : 4 ≤ i) (hj : j ∈ bar (i*L) L)
    (hv : v = L*(K*w)) (hf : nine T.f v i ≤ radius)
    (hc : Control T ((i-4)*v) (9*v) D R) :
    ∃ y ∈ bar ((j-4)*K) (9*K),
      nine T.f (K*w) j ^ 2 ≤ (1/100:ℝ)*nine T.f v i ^ 2 +
        1/(1000*(2^20:ℝ))*nine T.f w y ^ 2 +
        finePrice D * T.E ((i-4)*v) (9*v)^2 := by
  have hne : (bar ((j-4)*K) (9*K)).Nonempty := card_pos.mp (by
    rw [bar_size];exact Nat.mul_pos (by decide) K_pos)
  obtain ⟨y,hy,hm⟩ := exists_max_image _ (nine T.f w) hne
  subst v
  exact ⟨y,hy,recover_square (nine_nonneg ..) ((middle hw hi hj).recover hf hc hm)⟩

end Smooth

end Directions.BandGap.Lift.Polar
