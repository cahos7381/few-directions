/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfBand

/-!
# Local constraints on a chord joining unequal valuation levels
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Chord

open scoped ComplexConjugate
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {h : ℕ} {p a b x : ℂ}

/-- If the two endpoint sizes are at most b, the pole term and product
term either both have size at most b or have the same size. -/
def Balance (n : ℕ) (b u c : Γ) : Prop :=
  0<n → (u≤b ∧ c≤b) ∨ u=c

/-- When the two endpoint sizes differ, their larger size b must be
attained. More than six chords require exact balance of the opposite terms. -/
structure Budget (n : ℕ) (b u c : Γ) : Prop where
  balance : Balance n b u c
  active : 0<n → b≤u ∨ b≤c
  many : 6<n → b≤u ∧ u=c

namespace Row
variable (d : Row h p a b)
include d

theorem sizes (v : Valuation ℂ Γ) (hx : x∈band h p a b) :
    v x=v a ∧ v (partner p x)=v b := by
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  constructor
  · obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    rw [map_mul,valroot v d.pos hx',mul_one]
  obtain ⟨y,hy,h⟩ := mem_image.mp hy
  rw [←h,map_mul,valroot v d.pos hy,mul_one]

theorem equation (hx : x∈band h p a b) :
    p + conj p*x*partner p x=x+partner p x := by
  have he := through_partner (d.first hx) d.off
  unfold Through at he
  linear_combination he

theorem balance (v : Valuation ℂ Γ) (hab : v a≤v b) :
    Balance (band h p a b).card (v b) (v p) (v (conj p)*v a*v b) := by
  intro hn
  obtain ⟨x,hx⟩ := card_pos.mp hn
  have hs := d.sizes v hx
  have he := v.map_add_le (hs.1.le.trans hab) hs.2.le
  rw [←d.equation hx] at he
  by_cases h : v p=v (conj p*x*partner p x)
  · right
    rwa [map_mul,map_mul,hs.1,hs.2] at h
  left
  rw [v.map_add_of_distinct_val h,map_mul,map_mul,hs.1,hs.2,max_le_iff] at he
  exact he

end Row
end Residue
end HalfFan

end Directions.BandGap.Lift

