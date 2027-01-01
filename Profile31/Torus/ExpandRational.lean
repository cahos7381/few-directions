/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandBranch

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Specializes

open MvPolynomial

variable {w : Fin d → ℂ} {x x' y y' u z : ℂ}

abbrev Poly (d : ℕ) := MvPolynomial (Option (Fin d)) ℚ

def atTuple (q : Fin d → ℂ) (u : ℂ) : Poly d →ₐ[ℚ] ℂ :=
  MvPolynomial.aeval (fun i => i.elim u q)

/-- Paired values of one rational expression whose denominators at both points are nonzero. -/
def Pair (q : Fin d → ℂ) (u : ℂ) (w : Fin d → ℂ) (z x y : ℂ) : Prop :=
  ∃ f g : Poly d, atTuple q u g ≠ 0 ∧ atTuple w z g ≠ 0 ∧
    x = atTuple q u f / atTuple q u g ∧ y = atTuple w z f / atTuple w z g

namespace Pair

theorem poly (p : Poly d) : Pair q u w z (atTuple q u p) (atTuple w z p) :=
  ⟨p,1,by simp⟩

theorem left : Pair q u w z u z := by
  simpa [atTuple] using (poly (q:=q) (u:=u) (w:=w) (z:=z) (X none))

theorem right (i : Fin d) : Pair q u w z (q i) (w i) := by
  simpa [atTuple] using (poly (q:=q) (u:=u) (w:=w) (z:=z) (X (some i)))

theorem constant (c : ℚ) : Pair q u w z (algebraMap ℚ ℂ c) (algebraMap ℚ ℂ c) := by
  simpa [atTuple] using (poly (q:=q) (u:=u) (w:=w) (z:=z) (C c))

theorem add (h : Pair q u w z x y) (h' : Pair q u w z x' y') :
    Pair q u w z (x+x') (y+y') := by
  obtain ⟨f,g,hg,hg',rfl,rfl⟩ := h
  obtain ⟨a,b,hb,hb',rfl,rfl⟩ := h'
  refine ⟨f*b + a*g,g*b,?_,?_,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hg hb
  · rw [map_mul]; exact mul_ne_zero hg' hb'
  · simp only [map_add,map_mul]; field_simp
  · simp only [map_add,map_mul]; field_simp

theorem mul (h : Pair q u w z x y) (h' : Pair q u w z x' y') :
    Pair q u w z (x*x') (y*y') := by
  obtain ⟨f,g,hg,hg',rfl,rfl⟩ := h
  obtain ⟨a,b,hb,hb',rfl,rfl⟩ := h'
  refine ⟨f*a,g*b,?_,?_,?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hg hb
  · rw [map_mul]; exact mul_ne_zero hg' hb'
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [map_mul, map_mul, div_mul_div_comm]

theorem pow (h : Pair q u w z x y) (n : ℕ) : Pair q u w z (x^n) (y^n) := by
  obtain ⟨f,g,hg,hg',rfl,rfl⟩ := h
  refine ⟨f^n,g^n,?_,?_,?_,?_⟩
  · rw [map_pow]; exact pow_ne_zero _ hg
  · rw [map_pow]; exact pow_ne_zero _ hg'
  · rw [map_pow, map_pow, div_pow]
  · rw [map_pow, map_pow, div_pow]

theorem inv (h : Pair q u w z x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    Pair q u w z x⁻¹ y⁻¹ := by
  obtain ⟨f,g,hg,hg',rfl,rfl⟩ := h
  refine ⟨g,f,?_,?_,by rw [inv_div],by rw [inv_div]⟩
  · exact fun h => hx (by rw [h,zero_div])
  · exact fun h => hy (by rw [h,zero_div])

theorem zpow (h : Pair q u w z x y) (hx : x ≠ 0) (hy : y ≠ 0) (a : ℤ) :
    Pair q u w z (x^a) (y^a) := by
  cases a with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [zpow_negSucc,zpow_negSucc]
    exact (h.pow _).inv (pow_ne_zero _ hx) (pow_ne_zero _ hy)

theorem zero (h : Pair q u w z x y) (hs : Specializes q u w z) (hx : x = 0) :
    y = 0 := by
  obtain ⟨f,g,hg,_,rfl,rfl⟩ := h
  have hf := hs f ((div_eq_zero_iff.mp hx).resolve_right hg)
  change atTuple w z f = 0 at hf
  rw [hf,zero_div]

end Pair

theorem substitute (hs : Specializes q u w z) {q' w' : Fin m → ℂ}
    (hu : Pair q u w z x y) (hq : ∀ i, Pair q u w z (q' i) (w' i)) :
    Specializes q' x w' y := by
  intro f hf
  have h : Pair q u w z (atTuple q' x f) (atTuple w' y f) := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C a => simpa only [atTuple,aeval_C] using (Pair.constant (q:=q) (u:=u) (w:=w) (z:=z) a)
    | add f g ih jh => rw [map_add,map_add]; exact ih.add jh
    | mul_X f i ih =>
      rw [map_mul,map_mul]
      apply ih.mul
      cases i with
      | none => simpa [atTuple] using hu
      | some j => simpa [atTuple] using hq j
  exact h.zero hs hf

theorem power (hs : Specializes q u w z) (n : ℕ) :
    Specializes (fun i => q i^n) (u^n) (fun i => w i^n) (z^n) :=
  hs.substitute (Pair.left.pow n) (fun i => (Pair.right i).pow n)

end Specializes

end ComplexGap


end Directions.Critical
