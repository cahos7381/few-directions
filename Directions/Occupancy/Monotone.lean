module

public import Directions.Occupancy.Grid

/-!
# Dense monotone samples from quadratic fractions

For x ≤ y the numerator of f(y)-f(x) after clearing denominators
is (y-x) times a symmetric bilinear expression B(x,y). If the signs of
B(x,x) and the derivative of B(x,y) with respect to y are fixed on a
sample, then B(x,y) has the same weak sign as B(x,x). Splitting on the
denominator sign as well costs a factor of at most eight.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Grid

structure Quad (K : Type*) where
  a : K
  b : K
  c : K

def Quad.eval {K : Type*} [CommRing K] (q : Quad K) (x : K) : K :=
  q.a * x ^ 2 + q.b * x + q.c

def QuadraticSample (u v : Quad ℝ) (p : Pt) : Prop :=
  v.eval p.1 ≠ 0 ∧ p.2 * v.eval p.1 = u.eval p.1

theorem split {α : Type*} (S : Finset α) (P : α → Prop) :
    ∃ T ⊆ S, S.card ≤ 2 * T.card ∧ ((∀ x ∈ T, P x) ∨ ∀ x ∈ T, ¬P x) := by
  classical
  have he := card_filter_add_card_filter_not (s := S) P
  by_cases h : S.card ≤ 2 * (S.filter P).card
  · exact ⟨_, filter_subset P S, h, Or.inl (fun _ hx => (mem_filter.mp hx).2)⟩
  exact ⟨_, filter_subset (fun x => ¬P x) S, by omega,
    Or.inr (fun _ hx => (mem_filter.mp hx).2)⟩

def FixedSign (f : ℝ → ℝ) (S : Finset Pt) : Prop :=
  (∀ p ∈ S, 0 ≤ f p.1) ∨ ∀ p ∈ S, f p.1 ≤ 0

theorem fixed_sign (S : Finset Pt) (f : ℝ → ℝ) :
    ∃ T ⊆ S, S.card ≤ 2 * T.card ∧ FixedSign f T := by
  obtain ⟨T, hs, hc, he⟩ := split S (fun p => 0 ≤ f p.1)
  exact ⟨T, hs, hc, he.imp id (fun h p hp => le_of_not_ge (h p hp))⟩

theorem FixedSign.mono {f : ℝ → ℝ} {S T : Finset Pt} (h : FixedSign f S) (hs : T ⊆ S) :
    FixedSign f T := h.imp (fun he x hx => he x (hs hx)) (fun he x hx => he x (hs hx))

namespace Fraction

variable {u v : Quad ℝ} {S : Finset Pt} {p q : Pt}

def A (u v : Quad ℝ) := u.a * v.b - u.b * v.a
def B (u v : Quad ℝ) := u.a * v.c - u.c * v.a
def C (u v : Quad ℝ) := u.b * v.c - u.c * v.b

def form (u v : Quad ℝ) (x y : ℝ) :=
  A u v * x * y + B u v * (x + y) + C u v

def diag (u v : Quad ℝ) (x : ℝ) := form u v x x
def slope (u v : Quad ℝ) (x : ℝ) := A u v * x + B u v

theorem identity (hp : QuadraticSample u v p) (hq : QuadraticSample u v q) :
    (q.2 - p.2) * (v.eval p.1 * v.eval q.1) = (q.1 - p.1) * form u v p.1 q.1 := by
  calc
    _ = u.eval q.1 * v.eval p.1 - u.eval p.1 * v.eval q.1 := by
      rw [← hp.2, ← hq.2]
      ring
    _ = _ := by unfold form A B C Quad.eval; ring

theorem left (u v : Quad ℝ) (x y : ℝ) :
    form u v x y = diag u v x + (y - x) * slope u v x := by
  unfold diag form slope
  ring

theorem right (u v : Quad ℝ) (x y : ℝ) :
    form u v x y = diag u v y + (x - y) * slope u v y := by
  unfold diag form slope
  ring

theorem ordered_of_signs (hs : ∀ p ∈ S, QuadraticSample u v p)
    (hv : FixedSign v.eval S) (hd : FixedSign (diag u v) S)
    (hl : FixedSign (slope u v) S) : Ordered S := by
  have hpos : ∀ p ∈ S, ∀ q ∈ S, 0 < v.eval p.1 * v.eval q.1 := by
    intro p hp q hq
    rcases hv with h | h
    · exact mul_pos (lt_of_le_of_ne (h _ hp) (hs _ hp).1.symm)
        (lt_of_le_of_ne (h _ hq) (hs _ hq).1.symm)
    · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (h _ hp) (hs _ hp).1)
        (lt_of_le_of_ne (h _ hq) (hs _ hq).1)
  rcases hd with h | h
  · left
    intro p hp q hq hx
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (hpos p hp q hq)
    rw [identity (hs p hp) (hs q hq)]
    apply mul_nonneg (sub_nonneg.mpr hx)
    rcases hl with l | l
    · rw [left]
      exact add_nonneg (h _ hp) (mul_nonneg (sub_nonneg.mpr hx) (l _ hp))
    · rw [right]
      exact add_nonneg (h _ hq) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) (l _ hq))
  · right
    intro p hp q hq hx
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left _ (hpos p hp q hq)
    rw [identity (hs p hp) (hs q hq)]
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx)
    rcases hl with l | l
    · rw [right]
      exact add_nonpos (h _ hq) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (l _ hq))
    · rw [left]
      exact add_nonpos (h _ hp) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (l _ hp))

theorem extract (hs : ∀ p ∈ S, QuadraticSample u v p) :
    ∃ T ⊆ S, S.card ≤ 8 * T.card ∧ Ordered T := by
  obtain ⟨S₁, h₁, hn₁, hv⟩ := fixed_sign S v.eval
  obtain ⟨S₂, h₂, hn₂, hd⟩ := fixed_sign S₁ (diag u v)
  obtain ⟨T, ht, hn₃, hl⟩ := fixed_sign S₂ (slope u v)
  have hsub := ht.trans h₂
  exact ⟨T, hsub.trans h₁, by omega,
    ordered_of_signs (fun p hp => hs p (h₁ (hsub hp))) (hv.mono hsub) (hd.mono ht) hl⟩

end Fraction

end Grid
end Directions
