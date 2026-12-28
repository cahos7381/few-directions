module

public import Directions.Occupancy.RootIncidence

/-!
# Transporting a pencil of chords by cyclotomic conjugation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord

variable {h e : ℕ} {p x y z w u v : ℂ} {S : Finset ℂ}

def pencil {R : Type*} [CommRing R] (x y z w u v : R) :=
  (x*y-z*w)*(u+v-z-w) - (x+y-z-w)*(u*v-z*w)

theorem conjugated (hh : 0 < h) (he : e.Coprime h)
    (hx : x ∈ roots h) (hy : y ∈ roots h) (hz : z ∈ roots h) (hw : w ∈ roots h)
    (hu : u ∈ roots h) (hv : v ∈ roots h)
    (h₁ : Through p x y) (h₂ : Through p z w) (h₃ : Through p u v) :
    pencil (x^e) (y^e) (z^e) (w^e) (u^e) (v^e) = 0 := by
  let : NeZero h := ⟨hh.ne'⟩
  have hg := Apex.edge_root hh
  have hp : pencil x y z w u v = 0 := by
    unfold pencil
    unfold Through at h₁ h₂ h₃
    linear_combination (u*v-z*w)*h₁ + (x*y-u*v)*h₂ - (x*y-z*w)*h₃
  have enc (x : ℂ) (hx : x ∈ roots h) := hg.eq_pow_of_pow_eq_one ((mem_roots hh).mp hx)
  obtain ⟨i,_,rfl⟩ := enc _ hx
  obtain ⟨j,_,rfl⟩ := enc _ hy
  obtain ⟨k,_,rfl⟩ := enc _ hz
  obtain ⟨l,_,rfl⟩ := enc _ hw
  obtain ⟨m,_,rfl⟩ := enc _ hu
  obtain ⟨n,_,rfl⟩ := enc _ hv
  let X : Polynomial ℚ := Polynomial.X
  let P := pencil (X^i) (X^j) (X^k) (X^l) (X^m) (X^n)
  have eval (x : ℂ) : Polynomial.aeval x P = pencil (x^i) (x^j) (x^k) (x^l) (x^m) (x^n) := by
    simp [P,X,pencil]
  have ht := (eval (Apex.edge h)).trans hp
  rw [←minpoly.dvd_iff,←Polynomial.cyclotomic_eq_minpoly_rat hg hh,
    Polynomial.cyclotomic_eq_minpoly_rat (hg.pow_of_coprime e he) hh,minpoly.dvd_iff,eval] at ht
  simpa only [←pow_mul,mul_comm e] using ht

theorem injective_power (hh : 0 < h) (he : e.Coprime h)
    (hx : x ∈ roots h) (hy : y ∈ roots h) (hxy : x^e = y^e) : x = y := by
  have hy' := unit_ne (roots_unit hh hy)
  have hp : (x/y)^e = 1 := by rw [div_pow,hxy,div_self (pow_ne_zero _ hy')]
  have hq : (x/y)^h = 1 := by rw [div_pow,(mem_roots hh).mp hx,(mem_roots hh).mp hy,div_one]
  exact (div_eq_one_iff_eq hy').mp (orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp ((Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp)
      (orderOf_dvd_of_pow_eq_one hq)).trans (dvd_of_eq he.gcd_eq_one))))

theorem hit_chord (hh : 0 < h) (hp : ‖p‖ ≠ 1) (hx : x ∈ hits h p) :
    Through p x (partner p x) :=
  through_partner (roots_unit hh (mem_hits.mp hx).1) hp

/-- The two conjugated parameters need not be complex conjugates for
the argument. A single polynomial in six roots suffices. -/
theorem transfer (hh : 0 < h) (hp : ‖p‖ ≠ 1) (he : e.Coprime h)
    (hs : 2 < (hits h p).card) :
    ∃ A B : ℂ, ∀ u ∈ hits h p,
      A + u^e * (partner p u)^e * B = u^e + (partner p u)^e := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (hits h p).card by omega)
  let y := partner p x
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬hits h p ⊆ {x,y} by
    intro ht; exact hs.not_ge ((card_le_card ht).trans card_le_two))
  rw [mem_insert,mem_singleton,not_or] at hz'
  let w := partner p z
  obtain ⟨h₁,h₂,_⟩ := mem_hits.mp hx
  obtain ⟨h₃,h₄,_⟩ := mem_hits.mp hz
  have ht := hit_chord hh hp hx
  have hu := hit_chord hh hp hz
  have hd : x^e*y^e-z^e*w^e ≠ 0 := by
    rw [←mul_pow,←mul_pow,sub_ne_zero]
    intro h
    exact different ht hu hz'.1 hz'.2
      (injective_power hh he (mul_mem_roots hh h₁ h₂) (mul_mem_roots hh h₃ h₄) h)
  let B := (x^e+y^e-z^e-w^e)/(x^e*y^e-z^e*w^e)
  refine ⟨z^e+w^e-z^e*w^e*B,B,?_⟩
  intro u hu'
  obtain ⟨h₅,h₆,_⟩ := mem_hits.mp hu'
  have hc := conjugated hh he h₁ h₂ h₃ h₄ h₅ h₆ ht hu (hit_chord hh hp hu')
  unfold pencil at hc
  have hb : B*(x^e*y^e-z^e*w^e) = x^e+y^e-z^e-w^e := div_mul_cancel₀ _ hd
  change (x^e*y^e-z^e*w^e)*(u^e+(partner p u)^e-z^e-w^e) -
    (x^e+y^e-z^e-w^e)*(u^e*(partner p u)^e-z^e*w^e) = 0 at hc
  apply mul_left_cancel₀ hd
  linear_combination (u^e*(partner p u)^e-z^e*w^e)*hb - hc

end Polar

end Directions
