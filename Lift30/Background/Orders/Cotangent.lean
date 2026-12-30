module

public import Lift30.Background.Structure.HighSix

/-!
# A four-term cotangent relation with integer weights
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Cot

variable {h : ℕ}

/-- Clearing denominators in the sum of (1+x)/(1-x) for four variables. -/
def rel (a b c d : ℂ) : ℂ :=
  2 - a - b - c - d + a*b*c + a*b*d + a*c*d + b*c*d - 2*a*b*c*d

theorem fractions {a b c d : ℂ} (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hd : d ≠ 1) :
    rel a b c d = 0 ↔
    (1+a)/(1-a)+(1+b)/(1-b)+(1+c)/(1-c)+(1+d)/(1-d) = 0 := by
  have h₁ := sub_ne_zero.mpr ha.symm
  have h₂ := sub_ne_zero.mpr hb.symm
  have h₃ := sub_ne_zero.mpr hc.symm
  have h₄ := sub_ne_zero.mpr hd.symm
  unfold rel
  field_simp
  constructor
  · intro h;linear_combination 2*h
  intro h;linear_combination h/2

structure Letter (h : ℕ) where
  val : ℂ
  wt : ℤ
  root : val^(2*h) = 1
  unit : ‖val‖ = 1
  ne : val ≠ 1

def Letter.rev (a : Letter h) : Letter h := { a with wt := -a.wt }
def Letter.allowed (a : Letter h) (w : ℂ) := a.val^h = 1 ∨ a.val^2 = w

theorem Letter.nz (a : Letter h) : a.val ≠ 0 := unit_ne a.unit

/-- Equal weights in the cleared equation vanish independently. -/
def weighted (a b c d : Letter h) (f : ℤ → ℂ) : ℂ :=
    2*f 0 - a.val*f a.wt - b.val*f b.wt - c.val*f c.wt - d.val*f d.wt +
    a.val*b.val*c.val*f (a.wt+b.wt+c.wt) + a.val*b.val*d.val*f (a.wt+b.wt+d.wt) +
    a.val*c.val*d.val*f (a.wt+c.wt+d.wt) + b.val*c.val*d.val*f (b.wt+c.wt+d.wt) -
    2*a.val*b.val*c.val*d.val*f (a.wt+b.wt+c.wt+d.wt)

structure Circuit (a b c d : Letter h) : Prop where
  vanishes : ∀ f, weighted a b c d f = 0
  motion : a.wt ≠ 0 ∨ b.wt ≠ 0 ∨ c.wt ≠ 0 ∨ d.wt ≠ 0
  free : a.val*b.val ≠ 1 ∧ a.val*c.val ≠ 1 ∧ a.val*d.val ≠ 1 ∧
    b.val*c.val ≠ 1 ∧ b.val*d.val ≠ 1 ∧ c.val*d.val ≠ 1
  distinct : ∀ w, a.allowed w → b.allowed w → c.allowed w → d.allowed w → False

namespace Circuit

variable {a b c d : Letter h}

theorem swap (r : Circuit a b c d) : Circuit b a c d := by
  refine ⟨?_,?_,?_,fun w hb ha => r.distinct w ha hb⟩
  · intro f
    have z := r.vanishes f
    simp only [weighted,add_comm,add_left_comm] at z ⊢
    linear_combination z
  · have := r.motion;tauto
  have := r.free
  rw [mul_comm b.val a.val]
  tauto

theorem mid (r : Circuit a b c d) : Circuit a c b d := by
  refine ⟨?_,?_,?_,fun w ha hc hb => r.distinct w ha hb hc⟩
  · intro f
    have z := r.vanishes f
    simp only [weighted,add_comm,add_left_comm] at z ⊢
    linear_combination z
  · have := r.motion;tauto
  have := r.free
  rw [mul_comm c.val b.val]
  tauto

theorem last (r : Circuit a b c d) : Circuit a b d c := by
  refine ⟨?_,?_,?_,fun w ha hb hd hc => r.distinct w ha hb hc hd⟩
  · intro f
    have z := r.vanishes f
    simp only [weighted,add_comm,add_left_comm] at z ⊢
    linear_combination z
  · have := r.motion;tauto
  have := r.free
  rw [mul_comm d.val c.val]
  tauto

theorem rev (r : Circuit a b c d) : Circuit a.rev b.rev c.rev d.rev := by
  refine ⟨?_,by simpa [Letter.rev] using r.motion,r.free,r.distinct⟩
  intro f
  simpa only [weighted,Letter.rev,neg_zero,neg_add] using r.vanishes (fun i => f (-i))

end Circuit


theorem Circuit.ordered {a b c d : Letter h} (r : Circuit a b c d) :
    ∃ x y z w : Letter h, Circuit x y z w ∧ x.wt ≤ y.wt ∧ y.wt ≤ z.wt ∧ z.wt ≤ w.wt := by
  have h₁ : ∃ x y z w : Letter h, Circuit x y z w ∧ x.wt ≤ y.wt ∧ z.wt ≤ w.wt := by
    rcases le_total a.wt b.wt with hl|hl <;> rcases le_total c.wt d.wt with hr|hr
    · exact ⟨_,_,_,_,r,hl,hr⟩
    · exact ⟨_,_,_,_,r.last,hl,hr⟩
    · exact ⟨_,_,_,_,r.swap,hl,hr⟩
    exact ⟨_,_,_,_,r.swap.last,hl,hr⟩
  obtain ⟨a,b,c,d,r,hab,hcd⟩ := h₁
  have h₂ : ∃ x y z w : Letter h, Circuit x y z w ∧ x.wt ≤ y.wt ∧ x.wt ≤ z.wt ∧ z.wt ≤ w.wt := by
    rcases le_total a.wt c.wt with hl|hl
    · exact ⟨_,_,_,_,r,hab,hl,hcd⟩
    exact ⟨_,_,_,_,r.mid.swap.last.mid,hcd,hl,hab⟩
  obtain ⟨x,y,z,w,H,hxy,hxz,hzw⟩ := h₂
  rcases le_total y.wt w.wt with hy|hy
  · rcases le_total y.wt z.wt with hm|hm
    · exact ⟨_,_,_,_,H,hxy,hm,hzw⟩
    exact ⟨_,_,_,_,H.mid,hxz,hm,hy⟩
  exact ⟨_,_,_,_,H.mid.last,hxz,hzw,hy⟩

end Cot

end Directions
