/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Pell.PellSeparate
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Pell

variable {D n a b u v s w d f : ℤ}

def tag (a b n u v : ℤ) := Int.gcd (u*b-a*v) n

theorem coprime_factor (h : IsCoprime n b) (hd : d ∣ n) : IsCoprime d b := by
  obtain ⟨x,rfl⟩ := hd
  exact h.of_mul_left_left

theorem coprime_norm (h : a^2 - D*b^2 = n) (hp : IsCoprime a b) : IsCoprime n b := by
  have he : n = a^2+(-D*b)*b := by rw [← h]; ring
  rw [he]
  exact hp.pow_left.add_mul_right_left _

theorem tag_left (h : (tag a b n u v : ℤ) = d) : d ∣ u*b-a*v := by
  rw [← h]
  exact Int.gcd_dvd_left _ _

theorem tag_right (h : (tag a b n u v : ℤ) = d) : d ∣ n := by
  rw [← h]
  exact Int.gcd_dvd_right _ _

theorem complementary (hn : n ≠ 0) (hn' : n = d*f)
    (h : u^2-D*v^2=n) (h' : a^2-D*b^2=n)
    (he : (tag a b n u v : ℤ) = d) : f ∣ u*b + a*v := by
  have hd : d ≠ 0 := left_ne_zero_of_mul (hn'.symm ▸ hn : d*f ≠ 0)
  have hp : IsCoprime ((u*b-a*v)/d) f := by
    have hi := Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_right (u*b-a*v) hn)
    unfold tag at he
    rw [he, show n/d=f from hn' ▸ Int.mul_ediv_cancel_left f hd] at hi
    exact Int.isCoprime_iff_gcd_eq_one.mpr hi
  apply hp.symm.dvd_of_dvd_mul_left
  use b^2-v^2
  apply mul_left_cancel₀ hd
  rw [← mul_assoc,Int.mul_ediv_cancel' (tag_left he),← mul_assoc,← hn']
  linear_combination b^2*h - v^2*h'

theorem common_tag (hd : d ∣ n) (hp : IsCoprime n b) (h₀ : a^2-D*b^2=n)
    (hu : d ∣ u*b-a*v) (hs : d ∣ s*b-a*w) : d ∣ u*s-D*v*w := by
  apply ((coprime_factor hp hd).pow_right (n:=2)).dvd_of_dvd_mul_right
  have he : (u*s-D*v*w)*b^2 =
      (u*b-a*v)*(s*b) + (s*b-a*w)*(a*v) + n*(v*w) := by
    linear_combination (v*w)*h₀
  rw [he]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hs _))
    (dvd_mul_of_dvd_left hd _)

/-- The common divisor of the two factors of n divides 4. This slightly
weaker version of the usual bound avoids all special treatment of two. -/
theorem tag_overlap (hn : n = d*f) (hD : Squarefree D)
    (hp : IsCoprime n b) (hq : IsCoprime n v)
    (h₀ : a^2-D*b^2=n) (hu : d ∣ u*b-a*v) (hu' : f ∣ u*b+a*v) :
    (Int.gcd d f : ℤ) ∣ 4 := by
  let g : ℤ := Int.gcd d f
  have gl : g ∣ d := Int.gcd_dvd_left _ _
  have gr : g ∣ f := Int.gcd_dvd_right _ _
  have hg : g*g ∣ n := hn.symm ▸ mul_dvd_mul gl gr
  have h₂ : g ∣ 2*a := by
    apply (coprime_factor hq (dvd_trans (dvd_mul_right g g) hg)).dvd_of_dvd_mul_right
    rw [show 2*a*v = (u*b+a*v)-(u*b-a*v) by ring]
    exact dvd_sub (gr.trans hu') (gl.trans hu)
  apply hD.dvd_of_squarefree_of_mul_dvd_mul_right
  apply ((coprime_factor hp hg).pow_right (n:=2)).dvd_of_dvd_mul_right
  rw [show D*4*b^2 = (2*a)*(2*a)-n*4 by linear_combination -4*h₀]
  exact dvd_sub (mul_dvd_mul h₂ h₂) (dvd_mul_of_dvd_left hg _)

theorem double_quotient {L : ℤ} (hd : d ∣ L) (hf : f ∣ L)
    (hg : (Int.gcd d f:ℤ) ∣ 4) : d*f ∣ 4*L := by
  obtain ⟨r,hr⟩ := hd
  obtain ⟨s,hs⟩ := hf
  obtain ⟨q,hq⟩ := hg
  use q*(s*d.gcdA f+r*d.gcdB f)
  rw [hq, Int.gcd_eq_gcd_ab]
  linear_combination f*d.gcdB f*q*hr + d*d.gcdA f*q*hs

theorem same_tag (hn : n ≠ 0) (hD : Squarefree D)
    (h₀ : a^2-D*b^2=n) (hp : IsCoprime a b)
    (h : u^2-D*v^2=n) (hq : IsCoprime u v) (h' : s^2-D*w^2=n)
    (he : tag a b n u v = tag a b n s w) : n ∣ 4*(u*s-D*v*w) := by
  let d : ℤ := tag a b n u v
  have hu : (tag a b n u v:ℤ) = d := rfl
  have hs : (tag a b n s w:ℤ) = d := congrArg Nat.cast he.symm
  have hd := tag_right hu
  obtain ⟨f,hf⟩ := hd
  have hu' := complementary hn hf h h₀ hu
  have hs' := complementary hn hf h' h₀ hs
  have hP := coprime_norm h₀ hp
  have hg := tag_overlap hf hD hP (coprime_norm h hq) h₀ (tag_left hu) hu'
  have hl := common_tag (tag_right hu) hP h₀ (tag_left hu) (tag_left hs)
  have hr : f ∣ u*s-D*v*w := by
    refine common_tag (a:=-a) (b:=b) (n:=n) ?_ hP ?_ ?_ ?_
    · rw [hf]
      exact dvd_mul_left _ _
    · rwa [neg_sq]
    · simpa only [neg_mul, sub_neg_eq_add] using hu'
    · simpa only [neg_mul, sub_neg_eq_add] using hs'
  rw [hf]
  exact double_quotient hl hr hg

end Pell

end Directions.Grid
