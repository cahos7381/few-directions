module

public import Addenda.Asymptotics.Escape28Bernstein

/-!
# Certified positivity by successive bisection of three homogeneous coordinates
-/

@[expose] public section
noncomputable section

namespace Directions.BandGap.Escape28.Radial

abbrev Box := V3 (V6 (V7 ℤ))

def test : Box → Bool := check3 (check6 (check7 (fun x => decide (0 ≤ (x:ℤ)))))

def value (p : Box) (a b x y z w : ℝ) :=
  value3 (value6 (value7 (fun k : ℤ => (k : ℝ)) z w) x y) a b p

def Good (p : Box) : Prop :=
  ∀ a b x y z w : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w →
    0 ≤ value p a b x y z w

theorem accepted {p : Box} (ht : test p = true) : Good p := by
  intro a b x y z w ha hb hx hy hz hw
  refine value3_nonneg (fun _ h => value6_nonneg (fun _ g =>
    value7_nonneg ?_ hz hw g) hx hy h) ha hb ht
  intro k hk
  exact_mod_cast of_decide_eq_true hk

def leftW : Box → Box := left3

theorem leftW_value (p : Box) (a b x y z w : ℝ) :
    value (leftW p) a b x y z w = value p (2*a+b) b x y z w := by
  exact left3_eval (value6_add (value7_add intLinear z w) x y) a b p

def rightW : Box → Box := right3

theorem rightW_value (p : Box) (a b x y z w : ℝ) :
    value (rightW p) a b x y z w = value p a (a+2*b) x y z w := by
  exact right3_eval (value6_add (value7_add intLinear z w) x y) a b p

theorem cutW {p : Box} (hl : Good (leftW p)) (hr : Good (rightW p)) : Good p := by
  intro a b x y z w ha hb hx hy hz hw
  rcases le_total b a with h|h
  · have he := hl ((a-b)/2) b x y z w (by linarith) hb hx hy hz hw
    rw [leftW_value, show 2*((a-b)/2)+b = a by ring] at he
    exact he
  have he := hr a ((b-a)/2) x y z w ha (by linarith) hx hy hz hw
  rw [rightW_value, show a+2*((b-a)/2) = b by ring] at he
  exact he

def leftR : Box → Box := apply3 left6

theorem leftR_value (p : Box) (a b x y z w : ℝ) :
    value (leftR p) a b x y z w = value p a b (2*x+y) y z w := by
  unfold value leftR
  rw [value3_apply,show value6 (value7 _ z w) x y ∘ left6 =
    value6 (value7 (fun k : ℤ => (k:ℝ)) z w) (2*x+y) y from
      funext (left6_eval (value7_add intLinear z w) x y)]

def rightR : Box → Box := apply3 right6

theorem rightR_value (p : Box) (a b x y z w : ℝ) :
    value (rightR p) a b x y z w = value p a b x (x+2*y) z w := by
  unfold value rightR
  rw [value3_apply,show value6 (value7 _ z w) x y ∘ right6 =
    value6 (value7 (fun k : ℤ => (k:ℝ)) z w) x (x+2*y) from
      funext (right6_eval (value7_add intLinear z w) x y)]

theorem cutR {p : Box} (hl : Good (leftR p)) (hr : Good (rightR p)) : Good p := by
  intro a b x y z w ha hb hx hy hz hw
  rcases le_total y x with h|h
  · have he := hl a b ((x-y)/2) y z w ha hb (by linarith) hy hz hw
    rw [leftR_value, show 2*((x-y)/2)+y = x by ring] at he
    exact he
  have he := hr a b x ((y-x)/2) z w ha hb hx (by linarith) hz hw
  rw [rightR_value, show x+2*((y-x)/2) = y by ring] at he
  exact he

def leftV : Box → Box := apply3 (apply6 left7)

theorem leftV_value (p : Box) (a b x y z w : ℝ) :
    value (leftV p) a b x y z w = value p a b x y (2*z+w) w := by
  unfold value leftV
  rw [value3_apply]
  congr 1
  funext b
  rw [Function.comp_apply,value6_apply,show value7 _ z w ∘ left7 =
    value7 (fun k : ℤ => (k:ℝ)) (2*z+w) w from
      funext (left7_eval intLinear z w)]

def rightV : Box → Box := apply3 (apply6 right7)

theorem rightV_value (p : Box) (a b x y z w : ℝ) :
    value (rightV p) a b x y z w = value p a b x y z (z+2*w) := by
  unfold value rightV
  rw [value3_apply]
  congr 1
  funext b
  rw [Function.comp_apply,value6_apply,show value7 _ z w ∘ right7 =
    value7 (fun k : ℤ => (k:ℝ)) z (z+2*w) from
      funext (right7_eval intLinear z w)]

theorem cutV {p : Box} (hl : Good (leftV p)) (hr : Good (rightV p)) : Good p := by
  intro a b x y z w ha hb hx hy hz hw
  rcases le_total w z with h|h
  · have he := hl a b x y ((z-w)/2) w ha hb hx hy (by linarith) hw
    rw [leftV_value, show 2*((z-w)/2)+w = z by ring] at he
    exact he
  have he := hr a b x y z ((w-z)/2) ha hb hx hy hz (by linarith)
  rw [rightV_value, show z+2*((w-z)/2) = w by ring] at he
  exact he

end Directions.BandGap.Escape28.Radial
