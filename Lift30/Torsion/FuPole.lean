/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuMissing
public import Directions.Occupancy.PolarBound

/-!
# The chord involution in symmetric coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord Polar
open scoped ComplexConjugate
variable {p q x y s t : ℂ} {h m : ℕ} {U : Finset ℂ}

def ray (p q : ℂ) : Form := ⟨-q, 1, -1, p⟩

theorem ray_iff : (ray p q).Holds x y ↔ p + x*y*q = x+y := by
  simp only [ray, Form.Holds]
  constructor <;> intro e <;> linear_combination -e

theorem ray_symm (e : (ray p q).Holds x y) : (ray p q).Holds y x := by
  rw [ray_iff, mul_comm y, add_comm y]
  exact ray_iff.mp e

theorem pole_proper (ho : ‖p‖ ≠ 1) : (ray p (conj p)).Proper := by
  intro h
  change -(conj p)*p = 1*(-1) at h
  have e := congrArg norm h
  rw [norm_mul, norm_neg, norm_conj, norm_mul, norm_neg, norm_one] at e
  exact ho (by nlinarith [norm_nonneg p])

theorem pole_mixed (hp : p ≠ 0) : (ray p (conj p)).Mixed :=
  ⟨Or.inr hp, Or.inl one_ne_zero⟩

theorem ray_holds (hx : ‖x‖ = 1) (ho : ‖p‖ ≠ 1) :
    (ray p (conj p)).Holds x (partner p x) :=
  ray_iff.mpr (through_partner hx ho)

theorem pole_sample (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hx : ∀ x ∈ U, x ∈ roots h) (hy : ∀ x ∈ U, partner p x ∈ roots h) :
    Sample U id (partner p) h (ray p (conj p)) := by
  have he (x) (hi : x ∈ U) := ray_holds (roots_unit hh (hx x hi)) ho
  refine ⟨Function.injective_id.injOn,?_,hx,hy,pole_proper ho,pole_mixed hp,he⟩
  intro i hi j hj h
  exact (pole_proper ho).inject (he i hi) (by rw [h]; exact he j hj)

def ends (h : ℕ) (p : ℂ) := (roots h).filter fun x => partner p x ∈ roots h

theorem ends_sample (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    Sample (ends h p) id (partner p) h (ray p (conj p)) :=
  pole_sample hh hp ho (fun _ hi => (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)

theorem hit_sample (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    Sample (hits h p) id (partner p) h (ray p (conj p)) :=
  pole_sample hh hp ho (fun _ hi => (mem_hits.mp hi).1) (fun _ hi => (mem_hits.mp hi).2.1)

theorem swap_hit (hh : 0 < h) (ho : ‖p‖ ≠ 1) (hi : x ∈ hits h p) :
    partner p x ∈ hits h p ∧ partner p (partner p x) = x := by
  obtain ⟨hx,hy,hn⟩ := mem_hits.mp hi
  have ht : Through p (partner p x) x := by
    rw [Through, mul_comm (partner p x) x, add_comm (partner p x)]
    exact through_partner (roots_unit hh hx) ho
  have he := ht.partner_eq (roots_unit hh hy) ho
  refine ⟨mem_hits.mpr ⟨hy,?_,?_⟩,he⟩
  · simpa only [he] using hx
  rw [he]
  exact fun h => hn (by linear_combination h)

theorem transformed_ray (hh : 0 < h) {e : ℕ} (hc : e.Coprime h) (p : ℂ) :
    ∃ a b : ℂ, ∀ x ∈ roots h, ∀ y ∈ roots h, Through p x y →
      (ray a b).Holds (x^e) (y^e) := by
  obtain ⟨f,hf,ht⟩ := transport hh hc (one_ne_zero : (1:ℂ) ≠ 0)
  have fr (x) (hx : x ∈ roots h) : f x = x^e := by simpa [hf] using ht x hx 1
  refine ⟨f p, f (conj p), ?_⟩
  intro x hx y hy hp
  have hu := congrArg f (show p + x*y*conj p = x+y from hp)
  rw [map_add, map_add, ht _ (mul_mem_roots hh hx hy), mul_pow, fr _ hx, fr _ hy] at hu
  exact ray_iff.mpr hu

theorem hit_chart (hm : Odd m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hc : 2 < (hits (2*m) p).card) :
    ∃ a b : ℂ, Chart (hits (2*m) p) id (partner p) m (ray p (conj p)) (ray a b) ∧
      ∀ x ∈ roots (2*m), ∀ y ∈ roots (2*m), Through p x y →
        (ray a b).Holds (x^(m+2)) (y^(m+2)) := by
  have hh : 0 < 2*m := by obtain ⟨k,hk⟩ := hm; omega
  obtain ⟨a,b,he⟩ := transformed_ray hh (twice_coprime hm) p
  have H := hit_sample hh hp ho
  have hv (x) (hx : x ∈ hits (2*m) p) := he _ (H.hx x hx) _ (H.hy x hx) (hit_chord hh ho hx)
  have hg : (ray a b).Top := Or.inr one_ne_zero
  exact ⟨a,b,⟨H,hm,power_proper H hh (twice_coprime hm) hc hg hv,hv⟩,he⟩

end Directions.BandGap.Lift.Fu
