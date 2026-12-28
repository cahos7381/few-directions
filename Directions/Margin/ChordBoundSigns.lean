module

public import Directions.Margin.JamisonDistanceFrequency
public import Directions.Margin.JamisonUniversalTorus

/-!
# Split a pair of twice-odd layers by the two antipodal signs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Universal

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

theorem sign_power (ho : Odd m) (hx : x ∈ roots (2*m)) (hn : x^m ≠ 1) : -x ∈ roots m := by
  have ht := (mem_roots (show 0 < 2*m from Nat.mul_pos (by decide) ho.pos)).mp hx
  rw [mul_comm, pow_mul] at ht
  rw [mem_roots ho.pos, ho.neg_pow, (sq_eq_one_iff.mp ht).resolve_left hn, neg_neg]

theorem mark_side (hF : ¬round F) (hr : 0 < r) (ho : Odd m)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots m) (hy : ∀ p ∈ s, p.2 ∈ roots (2*m))
    (hl : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    s.card ≤ (if a=b then 12 else 16) + (if a= -b then 12 else 16) := by
  let f (p : ℂ × ℂ) : ℂ × ℂ := (p.1,-p.2)
  have hi : Function.Injective f := by
    intro p q hp
    simpa [f,Prod.ext_iff] using hp
  rw [← card_filter_add_card_filter_not (s:=s) (fun p => p.2^m=1)]
  apply Nat.add_le_add
  · apply odd_layer hF hr ho ha hb
    · exact fun p hp => hx p (mem_filter.mp hp).1
    · exact fun p hp => (mem_roots ho.pos).mpr (mem_filter.mp hp).2
    · exact fun p hp => hl p (mem_filter.mp hp).1
  rw [← card_image_of_injective _ hi]
  apply odd_layer hF hr ho ha (show ‖-b‖ = 1 by simpa)
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact hx p (mem_filter.mp hp).1
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact sign_power ho (hy p (mem_filter.mp hp).1) (mem_filter.mp hp).2
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  simpa only [f,neg_mul_neg] using hl p (mem_filter.mp hp).1

theorem even_odd_layer (hF : ¬round F) (hr : 0 < r) (ho : Odd m)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ∀ p ∈ s, p.1 ∈ roots (2*m)) (hy : ∀ p ∈ s, p.2 ∈ roots (2*m))
    (hl : ∀ p ∈ s, ‖F (a*p.1) - F (b*p.2)‖ = r) :
    s.card ≤ if a=b ∨ a= -b then 56 else 64 := by
  let f (p : ℂ × ℂ) : ℂ × ℂ := (-p.1,p.2)
  have hi : Function.Injective f := by
    intro p q hp
    simpa [f,Prod.ext_iff] using hp
  rw [← card_filter_add_card_filter_not (s:=s) (fun p => p.1^m=1)]
  apply Nat.le_trans (Nat.add_le_add
    (b := (if a=b then 12 else 16) + (if a= -b then 12 else 16))
    (d := (if -a=b then 12 else 16) + (if -a= -b then 12 else 16)) ?_ ?_)
  · simp only [neg_eq_iff_eq_neg,neg_neg]
    by_cases h₁ : a=b <;> by_cases h₂ : a= -b <;> simp [h₁,h₂] <;> split_ifs <;> decide
  · apply mark_side hF hr ho ha hb
    · exact fun p hp => (mem_roots ho.pos).mpr (mem_filter.mp hp).2
    · exact fun p hp => hy p (mem_filter.mp hp).1
    · exact fun p hp => hl p (mem_filter.mp hp).1
  rw [← card_image_of_injective _ hi]
  apply mark_side hF hr ho (show ‖-a‖ = 1 by simpa) hb
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact sign_power ho (hx p (mem_filter.mp hp).1) (mem_filter.mp hp).2
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact hy p (mem_filter.mp hp).1
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  simpa only [f,neg_mul_neg] using hl p (mem_filter.mp hp).1

end Chord.Universal

end Directions
