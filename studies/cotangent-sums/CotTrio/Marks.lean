/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Descent

/-!
# Passing between sorted rational arguments and unordered pairs of roots
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

open EvenStep
open Complex (I)

variable {c : ℝ} {q r : ℚ × ℚ}

/-- The unordered endpoints of the chord associated to an ordered pair of arguments. -/
def mark (q : ℚ × ℚ) : Finset ℂ := {point q.1,point q.2}

def admissible (q : ℚ × ℚ) : Prop := 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 < 1

def labels (c : ℝ) : Set (Finset ℂ) := mark '' solutions c

namespace Trio

theorem mark_inj (hq : admissible q) (hr : admissible r) (he : mark q=mark r) : q=r := by
  have lo {x y} (hx : admissible x) (hy : admissible y) (ha : mark x=mark y) :
      y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
    have h₁ : point x.1 ∈ mark y := by rw [←ha];exact mem_insert_self _ _
    have h₂ : point x.2 ∈ mark y := by rw [←ha];simp [mark]
    simp only [mark,mem_insert,mem_singleton] at h₁ h₂
    have hx' := hx.2.1.trans_lt hx.2.2
    have hy' := hy.2.1.trans_lt hy.2.2
    have hx'' := hx.1.le.trans hx.2.1
    have hy'' := hy.1.le.trans hy.2.1
    constructor
    · rcases h₁ with h|h
      · exact (point_injective hx.1.le hx' hy.1.le hy' h).ge
      rw [point_injective hx.1.le hx' hy'' hy.2.2 h]
      exact hy.2.1
    rcases h₂ with h|h
    · rw [point_injective hx'' hx.2.2 hy.1.le hy' h]
      exact hy.2.1
    exact (point_injective hx'' hx.2.2 hy'' hy.2.2 h).le
  have h₁ := lo hq hr he
  have h₂ := lo hr hq he.symm
  exact Prod.ext (h₂.1.antisymm h₁.1) (h₁.2.antisymm h₂.2)

theorem read_table (hq : admissible q) : q∈solutions c ↔ mark q∈labels c := by
  refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨r,hr,he⟩
  rwa [←mark_inj ⟨hr.1,hr.2.1,hr.2.2.1⟩ hq he]

theorem root_arg (hh : 0<h) (hx : x^h=1) (hx' : x≠1) :
    ∃ r : ℚ, 0<r ∧ r<1 ∧ point r=x := by
  let : NeZero h := ⟨hh.ne'⟩
  obtain ⟨i,hi,e⟩ := (Complex.isPrimitiveRoot_exp h hh.ne').eq_pow_of_pow_eq_one hx
  have hi' : 0 < i := Nat.pos_of_ne_zero fun he => hx' (by rw [←e,he,pow_zero])
  refine ⟨i/h,by positivity,?_,?_⟩
  · rw [div_lt_one (by positivity)]
    exact_mod_cast hi
  rw [←e,←Complex.exp_natCast_mul,point]
  push_cast
  congr 1
  ring

theorem value_iff (hc : c≠0) (hx : x≠1) (hy : y≠1) :
    Through (pole c) x y ↔ value x + value y = I*c := by
  rw [linearize hc hx hy,plus hx,plus hy]
  unfold Witt.axis
  constructor <;> intro h
  · linear_combination 2*h
  linear_combination h/2

theorem pure (hh : 0<h) (hx : x^h=1) (hy : y^h=1) :
    value x + value y = I*(value x+value y).im := by
  have ha : conj (value x+value y)= -(value x+value y) := by
    rw [map_add,anti hh ((mem_roots hh).mpr hx),anti hh ((mem_roots hh).mpr hy),neg_add]
  have h := congrArg Complex.re ha
  rw [Complex.conj_re,Complex.neg_re] at h
  have he := Complex.re_add_im (value x+value y)
  rw [show (value x + value y).re=0 by linarith,Complex.ofReal_zero,zero_add] at he
  exact he.symm.trans (mul_comm _ _)

theorem mark_of_sum (hh : 0<h) (hc : c≠0) (hx : x^h=1) (hy : y^h=1)
    (hx' : x≠1) (hy' : y≠1) (hs : value x+value y = I*c) : {x,y}∈labels c := by
  have ht := (value_iff hc hx' hy').mpr hs
  clear hs
  obtain ⟨r,hr,hr',rfl⟩ := root_arg hh hx hx'
  obtain ⟨s,hs,hs',rfl⟩ := root_arg hh hy hy'
  rcases le_total r s with h|h
  · exact ⟨(r,s),⟨hr,h,hs',(chord_iff hc hr hr' hs hs').mp ht⟩,rfl⟩
  exact ⟨(s,r),⟨hs,h,hr',(chord_iff hc hs hs' hr hr').mp ht.swap⟩,pair_comm _ _⟩

theorem special (hc : c=2 ∨ c= -2) (hq : q∈solutions c) :
    q.1.den ∣ 24 ∧ q.2.den ∣ 24 := by
  rcases hc with rfl|rfl
  · rw [solutions_two] at hq
    simp only [mem_coe,positive,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  rw [solutions_neg_two] at hq
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  simp only [positive,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> norm_num [reflect]

theorem quarter_root (hc : c=2 ∨ c= -2) (hV : V∈labels c) (hx : x∈V) : x^24=1 := by
  obtain ⟨q,hq,rfl⟩ := hV
  obtain ⟨h₁,h₂⟩ := special hc hq
  rw [←mem_roots (by decide : 0<24)]
  simp only [mark,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact point_root (by decide) h₁
  exact point_root (by decide) h₂

end Trio

end Cotangent
