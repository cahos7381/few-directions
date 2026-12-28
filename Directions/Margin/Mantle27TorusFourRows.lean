module

public import Directions.Margin.Mantle27TorusExchange

/-!
# Four cosets cost at most 132 product coordinates
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

theorem four_rows {A B C D : Finset (ℂ × ℂ)}
    (hg : g^(8*h) ≠ 1) (a : Q.Row A h 1 1) (b : Q.Row B h 1 (g^2))
    (c : Q.Row C h g g) (d : Q.Row D h g⁻¹ g) :
    A.card + B.card + C.card + D.card ≤ 132 := by
  have hn := unit_ne c.ynorm
  have hu : g^(4*h) ≠ 1 := by
    intro he
    apply hg
    rw [show 8*h=4*h*2 by omega,pow_mul,he,one_pow]
  have hv : (g⁻¹)^(4*h) ≠ 1 := by simpa only [inv_pow,ne_eq,inv_eq_one] using hu
  obtain ⟨hc,hc',hc'',hc'''⟩ := c.cross_bound hu
  obtain ⟨hd,hd',hd'',hd'''⟩ := d.cross_bound hv
  have ha := a.small
  have hb := b.small
  have hab : A.card+B.card ≤ 68 := by
    by_cases h : Q.Aligned h 1
    · have := b.unaligned (align_both hg h)
      omega
    have := a.unaligned h
    omega
  by_cases h : Q.Aligned h g
  · have ha' := a.unaligned (fun ht => align_left hu ht h)
    have hb' := b.unaligned (align_right hn hu h)
    by_cases h₁ : Q.Joint C
    · have := exchange a b c hu h₁
      omega
    by_cases h₂ : Q.Joint D
    · have := exchange a b d hv h₂
      omega
    have := hc'' h₁
    have := hd'' h₂
    omega
  have hc₁ := hc' h
  have hd₁ := hd' h
  by_cases h₁ : Q.Joint C
  · have := exchange a b c hu h₁
    omega
  by_cases h₂ : Q.Joint D
  · have := exchange a b d hv h₂
    omega
  have := hc''' h h₁
  have := hd''' h h₂
  omega

end Dyadic.Quad

end Directions.Biquad
