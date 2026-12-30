/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfStrict
public import Lift30.Pencils.HalfStretch

/-!
# At most four chords for unbalanced layers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu
open _root_.Directions.Chord

open scoped ComplexConjugate
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {h : ℕ} {p a b : ℂ}

namespace Row
variable (d : Row h p a b)
include d

theorem no_opposite (v : Valuation ℂ Γ) (hab : v a<v b) {x : ℂ} (hx : x∈band h p a b) :
    ¬((Fu.ray p (conj p)).scale a b).Holds (-(x/a)) (-(partner p x/b)) := by
  intro hf
  have he := d.chart.holds _ hx
  change ((Fu.ray p (conj p)).scale a b).Holds (x/a) (partner p x/b) at he
  rw [Form.scale_iff,ray_iff] at he hf
  have ht : b*(partner p x/b)= -(a*(x/a)) := by linear_combination (hf-he)/2
  rw [mul_div_cancel₀ _ (unit_ne d.right),mul_div_cancel₀ _ (unit_ne d.left)] at ht
  have hs := d.sizes v hx
  rw [←hs.2,ht,v.map_neg,hs.1] at hab
  exact hab.false

/-- A fifth chord forces the pole and product terms of the chord equation to balance. -/
theorem four (v : Valuation ℂ Γ) (hab : v a<v b) (hn : 4<(band h p a b).card) :
    v b≤v p ∧ v p=v (conj p)*v a*v b := by
  have hp : v b≤v p := by
    by_contra! he
    exact hn.not_ge ((d.inflates v hab he).no_antipode d.pos d.chart
      (fun _ hx => d.no_opposite v hab hx))
  have hq : v b≤v (conj p)*v a*v b := by
    by_contra! he
    have f := d.chart
    exact hn.not_ge ((d.deflates v hab he).no_antipode d.pos
      (F:=Fu.swap ((Fu.ray p (conj p)).scale a b))
      ⟨f.hj,f.hi,f.hy,f.hx,Fu.swap_proper f.proper,Fu.swap_mixed f.mixed,
        fun _ hx => Fu.swap_iff.mpr (f.holds _ hx)⟩
      (fun _ hx hf => d.no_opposite v hab hx (Fu.swap_iff.mp hf)))
  refine ⟨hp,?_⟩
  rcases d.balance v hab.le (by omega) with h|h
  · exact (h.1.trans hq).antisymm (h.2.trans hp)
  exact h

end Row
end Residue
end HalfFan

end Directions.BandGap.Lift
