module

public import Directions.Occupancy.Basic

/-!
# Homogeneous subdivision for tensor-product polynomials of degrees 3, 6, 7

All positive tests below reduce to integer arithmetic in the kernel.
-/

@[expose] public section
noncomputable section

namespace Directions.BandGap.Escape28.Radial

set_option maxHeartbeats 800000

structure Linear {A : Type} [AddCommGroup A] (e : A → ℝ) : Prop where
  add : ∀ p q, e (p+q) = e p + e q
  scale : ∀ (k : ℕ) p, e (k • p) = k * e p

theorem intLinear : Linear (fun a : ℤ => (a:ℝ)) := by
  constructor
  · simp
  intro k p
  simp


abbrev V3 (A : Type) := A × A × A × A

def apply3 {A B : Type} (f : A → B) (p : V3 A) : V3 B :=
  (f p.1, f p.2.1, f p.2.2.1, f p.2.2.2)

def check3 {A : Type} (f : A → Bool) (p : V3 A) : Bool :=
  f p.1 && 
  f p.2.1 && 
  f p.2.2.1 && 
  f p.2.2.2

def value3 {A : Type} (e : A → ℝ) (x y : ℝ) (p : V3 A) : ℝ :=
  e p.1 * x^3 * y^0 +
  e p.2.1 * x^2 * y^1 +
  e p.2.2.1 * x^1 * y^2 +
  e p.2.2.2 * x^0 * y^3

theorem value3_nonneg {A : Type} {f : A → Bool} {e : A → ℝ} {x y : ℝ} {p : V3 A}
    (he : ∀ a, f a = true → 0 ≤ e a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : check3 f p = true) : 0 ≤ value3 e x y p := by
  simp only [check3,Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
  have h0' := he _ h0
  have h1' := he _ h1
  have h2' := he _ h2
  have h3' := he _ h3
  unfold value3
  positivity

theorem value3_add {A : Type} [AddCommGroup A] {e : A → ℝ} (he : Linear e)
    (x y : ℝ) : Linear (value3 e x y) := by
  constructor
  · intro p q
    simp only [value3, Prod.fst_add, Prod.snd_add, he.add]
    ring
  intro k p
  simp only [value3,Prod.smul_fst,Prod.smul_snd,he.scale]
  ring

theorem value3_apply {A B : Type} (f : A → B) (e : B → ℝ)
    (x y : ℝ) (p : V3 A) :
    value3 e x y (apply3 f p) = value3 (e ∘ f) x y p := rfl

def left3 {A : Type} [AddCommGroup A] (p : V3 A) : V3 A :=
  ((8:ℕ) • p.1,
    (12:ℕ) • p.1 + (4:ℕ) • p.2.1,
    (6:ℕ) • p.1 + (4:ℕ) • p.2.1 + (2:ℕ) • p.2.2.1,
    (1:ℕ) • p.1 + (1:ℕ) • p.2.1 + (1:ℕ) • p.2.2.1 + (1:ℕ) • p.2.2.2)

theorem left3_eval {A : Type} [AddCommGroup A] {e : A → ℝ} (he : Linear e)
    (x y : ℝ) (p : V3 A) :
    value3 e x y (left3 p) = value3 e (2*x+y) y p := by
  simp only [value3,left3,he.add,he.scale]
  ring

def right3 {A : Type} [AddCommGroup A] (p : V3 A) : V3 A :=
  ((1:ℕ) • p.1 + (1:ℕ) • p.2.1 + (1:ℕ) • p.2.2.1 + (1:ℕ) • p.2.2.2,
    (2:ℕ) • p.2.1 + (4:ℕ) • p.2.2.1 + (6:ℕ) • p.2.2.2,
    (4:ℕ) • p.2.2.1 + (12:ℕ) • p.2.2.2,
    (8:ℕ) • p.2.2.2)

theorem right3_eval {A : Type} [AddCommGroup A] {e : A → ℝ} (he : Linear e)
    (x y : ℝ) (p : V3 A) :
    value3 e x y (right3 p) = value3 e x (x+2*y) p := by
  simp only [value3,right3,he.add,he.scale]
  ring

abbrev V6 (A : Type) := A × A × A × A × A × A × A

def apply6 {A B : Type} (f : A → B) (p : V6 A) : V6 B :=
  (f p.1, f p.2.1, f p.2.2.1, f p.2.2.2.1, f p.2.2.2.2.1, f p.2.2.2.2.2.1, f p.2.2.2.2.2.2)

def check6 {A : Type} (f : A → Bool) (p : V6 A) : Bool :=
  f p.1 && 
  f p.2.1 && 
  f p.2.2.1 && 
  f p.2.2.2.1 && 
  f p.2.2.2.2.1 && 
  f p.2.2.2.2.2.1 && 
  f p.2.2.2.2.2.2

def value6 {A : Type} (e : A → ℝ) (x y : ℝ) (p : V6 A) : ℝ :=
  e p.1 * x^6 * y^0 +
  e p.2.1 * x^5 * y^1 +
  e p.2.2.1 * x^4 * y^2 +
  e p.2.2.2.1 * x^3 * y^3 +
  e p.2.2.2.2.1 * x^2 * y^4 +
  e p.2.2.2.2.2.1 * x^1 * y^5 +
  e p.2.2.2.2.2.2 * x^0 * y^6

theorem value6_nonneg {A : Type} {f : A → Bool} {e : A → ℝ} {x y : ℝ} {p : V6 A}
    (he : ∀ a, f a = true → 0 ≤ e a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : check6 f p = true) : 0 ≤ value6 e x y p := by
  simp only [check6,Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  have h0' := he _ h0
  have h1' := he _ h1
  have h2' := he _ h2
  have h3' := he _ h3
  have h4' := he _ h4
  have h5' := he _ h5
  have h6' := he _ h6
  unfold value6
  positivity

theorem value6_add {A : Type} [AddCommGroup A] {e : A → ℝ} (he : Linear e)
    (x y : ℝ) : Linear (value6 e x y) := by
  constructor
  · intro p q
    simp only [value6, Prod.fst_add, Prod.snd_add, he.add]
    ring
  intro k p
  simp only [value6,Prod.smul_fst,Prod.smul_snd,he.scale]
  ring

theorem value6_apply {A B : Type} (f : A → B) (e : B → ℝ)
    (x y : ℝ) (p : V6 A) :
    value6 e x y (apply6 f p) = value6 (e ∘ f) x y p := rfl

def left6 {A : Type} [AddCommGroup A] (p : V6 A) : V6 A :=
  ((64:ℕ) • p.1,
    (192:ℕ) • p.1 + (32:ℕ) • p.2.1,
    (240:ℕ) • p.1 + (80:ℕ) • p.2.1 + (16:ℕ) • p.2.2.1,
    (160:ℕ) • p.1 + (80:ℕ) • p.2.1 + (32:ℕ) • p.2.2.1 + (8:ℕ) • p.2.2.2.1,
    (60:ℕ) • p.1 + (40:ℕ) • p.2.1 + (24:ℕ) • p.2.2.1 + (12:ℕ) • p.2.2.2.1 + (4:ℕ) • p.2.2.2.2.1,
    (12:ℕ) • p.1 + (10:ℕ) • p.2.1 + (8:ℕ) • p.2.2.1 + (6:ℕ) • p.2.2.2.1 + (4:ℕ) • p.2.2.2.2.1 + (2:ℕ) • p.2.2.2.2.2.1,
    (1:ℕ) • p.1 + (1:ℕ) • p.2.1 + (1:ℕ) • p.2.2.1 + (1:ℕ) • p.2.2.2.1 + (1:ℕ) • p.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.2)

theorem left6_eval {A : Type} [AddCommGroup A] {e : A → ℝ} (he : Linear e)
    (x y : ℝ) (p : V6 A) :
    value6 e x y (left6 p) = value6 e (2*x+y) y p := by
  simp only [value6,left6,he.add,he.scale]
  ring

def right6 {A : Type} [AddCommGroup A] (p : V6 A) : V6 A :=
  ((1:ℕ) • p.1 + (1:ℕ) • p.2.1 + (1:ℕ) • p.2.2.1 + (1:ℕ) • p.2.2.2.1 + (1:ℕ) • p.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.2,
    (2:ℕ) • p.2.1 + (4:ℕ) • p.2.2.1 + (6:ℕ) • p.2.2.2.1 + (8:ℕ) • p.2.2.2.2.1 + (10:ℕ) • p.2.2.2.2.2.1 + (12:ℕ) • p.2.2.2.2.2.2,
    (4:ℕ) • p.2.2.1 + (12:ℕ) • p.2.2.2.1 + (24:ℕ) • p.2.2.2.2.1 + (40:ℕ) • p.2.2.2.2.2.1 + (60:ℕ) • p.2.2.2.2.2.2,
    (8:ℕ) • p.2.2.2.1 + (32:ℕ) • p.2.2.2.2.1 + (80:ℕ) • p.2.2.2.2.2.1 + (160:ℕ) • p.2.2.2.2.2.2,
    (16:ℕ) • p.2.2.2.2.1 + (80:ℕ) • p.2.2.2.2.2.1 + (240:ℕ) • p.2.2.2.2.2.2,
    (32:ℕ) • p.2.2.2.2.2.1 + (192:ℕ) • p.2.2.2.2.2.2,
    (64:ℕ) • p.2.2.2.2.2.2)

theorem right6_eval {A : Type} [AddCommGroup A] {e : A → ℝ} (he : Linear e)
    (x y : ℝ) (p : V6 A) :
    value6 e x y (right6 p) = value6 e x (x+2*y) p := by
  simp only [value6,right6,he.add,he.scale]
  ring

abbrev V7 (A : Type) := A × A × A × A × A × A × A × A

def apply7 {A B : Type} (f : A → B) (p : V7 A) : V7 B :=
  (f p.1, f p.2.1, f p.2.2.1, f p.2.2.2.1, f p.2.2.2.2.1, f p.2.2.2.2.2.1, f p.2.2.2.2.2.2.1, f p.2.2.2.2.2.2.2)

def check7 {A : Type} (f : A → Bool) (p : V7 A) : Bool :=
  f p.1 && 
  f p.2.1 && 
  f p.2.2.1 && 
  f p.2.2.2.1 && 
  f p.2.2.2.2.1 && 
  f p.2.2.2.2.2.1 && 
  f p.2.2.2.2.2.2.1 && 
  f p.2.2.2.2.2.2.2

def value7 {A : Type} (e : A → ℝ) (x y : ℝ) (p : V7 A) : ℝ :=
  e p.1 * x^7 * y^0 +
  e p.2.1 * x^6 * y^1 +
  e p.2.2.1 * x^5 * y^2 +
  e p.2.2.2.1 * x^4 * y^3 +
  e p.2.2.2.2.1 * x^3 * y^4 +
  e p.2.2.2.2.2.1 * x^2 * y^5 +
  e p.2.2.2.2.2.2.1 * x^1 * y^6 +
  e p.2.2.2.2.2.2.2 * x^0 * y^7

theorem value7_nonneg {A : Type} {f : A → Bool} {e : A → ℝ} {x y : ℝ} {p : V7 A}
    (he : ∀ a, f a = true → 0 ≤ e a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : check7 f p = true) : 0 ≤ value7 e x y p := by
  simp only [check7,Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have h0' := he _ h0
  have h1' := he _ h1
  have h2' := he _ h2
  have h3' := he _ h3
  have h4' := he _ h4
  have h5' := he _ h5
  have h6' := he _ h6
  have h7' := he _ h7
  unfold value7
  positivity

theorem value7_add {A : Type} [AddCommGroup A] {e : A → ℝ} (he : Linear e)
    (x y : ℝ) : Linear (value7 e x y) := by
  constructor
  · intro p q
    simp only [value7, Prod.fst_add, Prod.snd_add, he.add]
    ring
  intro k p
  simp only [value7,Prod.smul_fst,Prod.smul_snd,he.scale]
  ring

theorem value7_apply {A B : Type} (f : A → B) (e : B → ℝ)
    (x y : ℝ) (p : V7 A) :
    value7 e x y (apply7 f p) = value7 (e ∘ f) x y p := rfl

def left7 {A : Type} [AddCommGroup A] (p : V7 A) : V7 A :=
  ((128:ℕ) • p.1,
    (448:ℕ) • p.1 + (64:ℕ) • p.2.1,
    (672:ℕ) • p.1 + (192:ℕ) • p.2.1 + (32:ℕ) • p.2.2.1,
    (560:ℕ) • p.1 + (240:ℕ) • p.2.1 + (80:ℕ) • p.2.2.1 + (16:ℕ) • p.2.2.2.1,
    (280:ℕ) • p.1 + (160:ℕ) • p.2.1 + (80:ℕ) • p.2.2.1 + (32:ℕ) • p.2.2.2.1 + (8:ℕ) • p.2.2.2.2.1,
    (84:ℕ) • p.1 + (60:ℕ) • p.2.1 + (40:ℕ) • p.2.2.1 + (24:ℕ) • p.2.2.2.1 + (12:ℕ) • p.2.2.2.2.1 + (4:ℕ) • p.2.2.2.2.2.1,
    (14:ℕ) • p.1 + (12:ℕ) • p.2.1 + (10:ℕ) • p.2.2.1 + (8:ℕ) • p.2.2.2.1 + (6:ℕ) • p.2.2.2.2.1 + (4:ℕ) • p.2.2.2.2.2.1 + (2:ℕ) • p.2.2.2.2.2.2.1,
    (1:ℕ) • p.1 + (1:ℕ) • p.2.1 + (1:ℕ) • p.2.2.1 + (1:ℕ) • p.2.2.2.1 + (1:ℕ) • p.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.2.2)

theorem left7_eval {A : Type} [AddCommGroup A] {e : A → ℝ} (he : Linear e)
    (x y : ℝ) (p : V7 A) :
    value7 e x y (left7 p) = value7 e (2*x+y) y p := by
  simp only [value7,left7,he.add,he.scale]
  ring

def right7 {A : Type} [AddCommGroup A] (p : V7 A) : V7 A :=
  ((1:ℕ) • p.1 + (1:ℕ) • p.2.1 + (1:ℕ) • p.2.2.1 + (1:ℕ) • p.2.2.2.1 + (1:ℕ) • p.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.2.1 + (1:ℕ) • p.2.2.2.2.2.2.2,
    (2:ℕ) • p.2.1 + (4:ℕ) • p.2.2.1 + (6:ℕ) • p.2.2.2.1 + (8:ℕ) • p.2.2.2.2.1 + (10:ℕ) • p.2.2.2.2.2.1 + (12:ℕ) • p.2.2.2.2.2.2.1 + (14:ℕ) • p.2.2.2.2.2.2.2,
    (4:ℕ) • p.2.2.1 + (12:ℕ) • p.2.2.2.1 + (24:ℕ) • p.2.2.2.2.1 + (40:ℕ) • p.2.2.2.2.2.1 + (60:ℕ) • p.2.2.2.2.2.2.1 + (84:ℕ) • p.2.2.2.2.2.2.2,
    (8:ℕ) • p.2.2.2.1 + (32:ℕ) • p.2.2.2.2.1 + (80:ℕ) • p.2.2.2.2.2.1 + (160:ℕ) • p.2.2.2.2.2.2.1 + (280:ℕ) • p.2.2.2.2.2.2.2,
    (16:ℕ) • p.2.2.2.2.1 + (80:ℕ) • p.2.2.2.2.2.1 + (240:ℕ) • p.2.2.2.2.2.2.1 + (560:ℕ) • p.2.2.2.2.2.2.2,
    (32:ℕ) • p.2.2.2.2.2.1 + (192:ℕ) • p.2.2.2.2.2.2.1 + (672:ℕ) • p.2.2.2.2.2.2.2,
    (64:ℕ) • p.2.2.2.2.2.2.1 + (448:ℕ) • p.2.2.2.2.2.2.2,
    (128:ℕ) • p.2.2.2.2.2.2.2)

theorem right7_eval {A : Type} [AddCommGroup A] {e : A → ℝ} (he : Linear e)
    (x y : ℝ) (p : V7 A) :
    value7 e x y (right7 p) = value7 e x (x+2*y) p := by
  simp only [value7,right7,he.add,he.scale]
  ring

end Directions.BandGap.Escape28.Radial
