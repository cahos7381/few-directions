/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Polynomial.CertSigns

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

variable {p : Problem} {t x y : ℝ}

/-- Out-of-range indexing returns a polynomial that is certainly positive.
For a disjunction the entire row is replaced by the singleton zero. -/
def Problem.n (p : Problem) (i : ℕ) : Poly :=
  if i % 2 = 0 then p.pos[i/2]?.getD 1 else p.neq[i/2]?.getD 1

def Problem.row (p : Problem) (i : ℕ) : List Poly := p.any[i]?.getD [0]

theorem getD_prop {α : Type*} (P : α → Prop) {l : List α} {d : α}
    (hp : ∀ a ∈ l, P a) (hd : P d) (i : ℕ) : P (l[i]?.getD d) := by
  cases e : l[i]? with
  | none => exact hd
  | some a => exact hp a (List.mem_of_getElem? e)

namespace Problem.Holds

theorem posAt (h : p.Holds t) (i : ℕ) : (p.pos[i]?.getD 1).Pos t :=
  getD_prop (fun a : Poly => a.Pos t) h.pos ⟨_,Poly.at1 t,one_pos⟩ i

theorem known (h : p.Holds t) (i : ℕ) : (p.n i).Ne t := by
  unfold Problem.n
  split
  · exact (h.posAt _).ne
  exact getD_prop (fun a : Poly => a.Ne t) h.neq ⟨_,Poly.at1 t,one_ne_zero⟩ _

theorem hits (h : p.Holds t) (i : ℕ) : ∃ a ∈ p.row i, a.At t 0 :=
  getD_prop (fun l : List Poly => ∃ a ∈ l, a.At t 0) h.any
    ⟨0,List.mem_singleton_self _,Poly.at0 _⟩ i

end Problem.Holds

def pairCheck {α β : Type*} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::l, b::r => f a b && pairCheck f l r
  | _,_ => false

theorem pairCheck_get {α β : Type*} {f : α → β → Bool} {l : List α} {r : List β}
    (hc : pairCheck f l r = true) {a : α} (ha : a ∈ l) : ∃ b, f a b = true := by
  induction l generalizing r with
  | nil => simp at ha
  | cons x l ih =>
    cases r with
    | nil => simp [pairCheck] at hc
    | cons y r =>
      rw [pairCheck,Bool.and_eq_true] at hc
      rcases List.mem_cons.mp ha with e|e
      · exact ⟨y,e.symm ▸ hc.1⟩
      exact ih hc.2 e

def Poly.away (p : Poly) := p.positive || (-p).positive

theorem Poly.At.ne_of_away {a : Poly} (h : a.At t x) (ht : 0 < t)
    (he : a.away = true) : x ≠ 0 := by
  rcases Bool.or_eq_true_iff.mp he with he|he
  · exact (h.positive ht he).ne'
  exact (neg_pos.mp (h.neg.positive ht he)).ne

/-- A pair of multipliers giving a fixed-sign combination. -/
structure Pair where
  a : List ℤ
  b : List ℤ

def Pair.good (s q : Poly) (c : Pair) :=
  (s * Poly.coeffs c.a + q * Poly.coeffs c.b).away

theorem Pair.impossible {s q : Poly} {c : Pair} (hs : s.At t 0) (hq : q.At t 0)
    (ht : 0 < t) (h : Pair.good s q c = true) : False := by
  obtain ⟨a,ha⟩ := Poly.atCoeffs t c.a
  obtain ⟨b,hb⟩ := Poly.atCoeffs t c.b
  exact ((hs.mul ha).add (hq.mul hb)).ne_of_away ht h (by ring)

/-- A positive linear combination of known strict inequalities with
coefficient polynomials that are positive on the positive half-line. -/
def blend (p : Problem) : List (ℕ × List ℤ) → Poly
  | [] => 0
  | (i,a)::l => (p.pos[i]?.getD 1)*Poly.coeffs a + blend p l

def weighted (l : List (ℕ × List ℤ)) :=
  l.all (fun a => (Poly.coeffs a.2).positive)

theorem blend_nonneg {l : List (ℕ × List ℤ)} (h : p.Holds t) (ht : 0 < t)
    (hc : weighted l = true) :
    ∃ x, (blend p l).At t x ∧ 0 ≤ x ∧ (l ≠ [] → 0 < x) := by
  induction l with
  | nil => exact ⟨0,Poly.at0 _,le_rfl,fun h => False.elim (h rfl)⟩
  | cons v l ih =>
    obtain ⟨i,a⟩ := v
    rw [weighted,List.all_cons,Bool.and_eq_true] at hc
    obtain ⟨x,hx,hx',_⟩ := ih hc.2
    obtain ⟨y,hy,hy'⟩ := h.posAt i
    obtain ⟨z,hz⟩ := Poly.atCoeffs t a
    have hp := add_pos_of_pos_of_nonneg (mul_pos hy' (hz.positive ht hc.1)) hx'
    exact ⟨_,(hy.mul hz).add hx,hp.le,fun _ => hp⟩

end Cert

end Directions.Critical
