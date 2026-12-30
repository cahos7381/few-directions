module

public import Addenda.Results.JamisonTenTorus
public import Directions.Margin.JamisonFourFrequency

/-!
# From odd products to directed chords on one rotated polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Five

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m k : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}
open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

def Limit (k : ℕ) : Prop :=
  ∀ {Y : Finset ℂ} {n : ℕ} {A B C : ℂ}, Ten28.Sample Y n A B C → Y.card ≤ k

theorem five : Limit 5 := fun s => jamison_odd_five_products s

def reflection (F : PlaneMap) (a : ℂ) :=
  (conj (tilt F)/(a*a))/(tilt F*(a*a))

theorem along_if (hl : ∀ {Y : Finset ℂ} {A B C : ℂ}, Ten28.Sample Y h A B C →
    C/A = reflection F a → Y.card ≤ k) (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (ha : ‖a‖ = 1) (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (he : ∀ p ∈ s, ‖F (a*p.1) - F (a*p.2)‖ = r) : s.card ≤ 2*k := by
  have hh := ho.pos
  have hu := fun p hp => roots_unit hh (hx p hp)
  have hv := fun p hp => roots_unit hh (hy p hp)
  have ht := mul_ne_zero (unit_ne ha) (unit_ne ha)
  have hn := tilt_ne hF
  have hc : conj (tilt F) ≠ 0 := by simpa
  let d := -(tilt F*(a*a))
  let f := -(conj (tilt F)/(a*a))
  let D := (↑(r^2) : ℂ)
  have hd : d ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hn ht)
  have hf : f ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc ht)
  have hD : D ≠ 0 := by unfold D; positivity
  have h₁ (q) (hq : q ∈ s.image coords) : q.1^h = 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [coords,div_pow,(mem_roots hh).mp (hx p hp),(mem_roots hh).mp (hy p hp),div_one]
  have h₂ (q) (hq : q ∈ s.image coords) : q.2^h = 1 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [coords,mul_pow,(mem_roots hh).mp (hx p hp),(mem_roots hh).mp (hy p hp),mul_one]
  have h₃ (q) (hq : q ∈ s.image coords) :
      ((-1)*q.1^2+2*q.1+(-1))*(d*q.2^2+mean F*q.2+f) = D*q.1*q.2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    simpa only [div_self (unit_ne ha),inv_one] using
      eq_coords F ha ha (hu p hp) (hv p hp) (he p hp)
  have hz (p) (hp : p ∈ s.image coords) := Ten28.root_ne ho (h₁ p hp)
  have hw (p) (hp : p ∈ s.image coords) :=
    Ten28.normalized (hz p hp) (Ten28.root_ne ho (h₂ p hp)) hD (h₃ p hp)
  rw [← single_cover (roots_separate ho) hx (fun p hp => unit_ne (hu p hp))
    (fun p hp => unit_ne (hv p hp))]
  refine (Ten28.multiplicity hz hw).trans (Nat.mul_le_mul_left 2
    (hl (A:=d/D) (B:=mean F/D) (C:=f/D) ?_ ?_))
  swap
  · unfold f d reflection
    rw [div_div_div_cancel_right₀ hD,neg_div_neg_eq]
  refine ⟨ho,div_ne_zero hd hD,div_ne_zero hf hD,?_,?_⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact h₂ p hp
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact ⟨p.1,h₁ p hp,hw p hp⟩

theorem along (hl : Limit k) (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (ha : ‖a‖ = 1) (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (he : ∀ p ∈ s, ‖F (a*p.1) - F (a*p.2)‖ = r) : s.card ≤ 2*k :=
  along_if (fun h _ => hl h) hF hr ho ha hx hy he

theorem aligned {n : ℕ} (hn : Odd n) (hax : reflection F a ^ n = 1)
    (hF : ¬round F) (hr : 0 < r) (ho : Odd h)
    (ha : ‖a‖ = 1) (hx : ∀ p ∈ s, p.1 ∈ roots h) (hy : ∀ p ∈ s, p.2 ∈ roots h)
    (he : ∀ p ∈ s, ‖F (a*p.1) - F (a*p.2)‖ = r) : s.card ≤ 8 := by
  apply along_if (k:=4) _ hF hr ho ha hx hy he
  intro Y A B C h h₁
  exact jamison_odd_reflection_four h hn (by rwa [h₁])

end Chord.Five

end Directions
