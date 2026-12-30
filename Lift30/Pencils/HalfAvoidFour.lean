/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfSharp

/-!
# Sharpness without an antipode at a sampled point
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

namespace Seed
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {d : ℕ} {w u b : ℂ}

theorem four (s : Seed v w u b d) :
    ∃ T : Finset (ℂ × ℂ), T.card=4 ∧ Sample T Prod.fst Prod.snd (6*d) (rotor w u b) ∧
      Expands v T Prod.fst Prod.snd ∧
      ∀ t∈T, ¬(rotor w u b).Holds (-t.1) (-t.2) := by
  have ho : (1,1)∈pentagon w u b := by simp [pentagon]
  let T := (pentagon w u b).erase (1,1)
  have hs : T ⊆ pentagon w u b := erase_subset _ _
  have h := s.sample
  refine ⟨T,by unfold T;rw [card_erase_of_mem ho,s.size],
    ⟨h.hi.mono (coe_subset.mpr hs),h.hj.mono (coe_subset.mpr hs),fun i hi => h.hx i (hs hi),
      fun i hi => h.hy i (hs hi),h.proper,h.mixed,fun i hi => h.holds i (hs hi)⟩,?_,?_⟩
  · intro i hi
    obtain ⟨c,hc,hc',he⟩ := s.expands i (hs hi)
    exact ⟨c,hc,hc',fun j hj => he j (hs hj)⟩
  intro i hi he
  have hf := s.holds (hs hi)
  simp only [rotor,Form.Holds] at hf he
  obtain ⟨hl,hm,_⟩ := s.levels
  have hx : w*u+b ≠ 0 := by intro e;rw [e,map_zero] at hm;exact zero_ne_one hm
  have hy : w+b*u ≠ 0 := by intro e;rw [e,map_zero] at hl;exact zero_ne_one hl
  have ht : i.1=i.2 := by
    apply mul_left_cancel₀ hx
    linear_combination (he-hf)/2
  have ht' : i.1*i.2=1 := by
    apply mul_left_cancel₀ hy
    linear_combination -(he+hf)/2
  rw [←ht,←sq] at ht'
  rcases sq_eq_one_iff.mp ht' with h1|h1
  · exact (mem_erase.mp hi).1 (Prod.ext h1 (ht.symm.trans h1))
  obtain ⟨c,_,hc,hd⟩ := s.expands (1,1) ho
  have hb := hd i (hs hi)
  change v (1-i.1) = c*v (1-i.2) at hb
  rw [←ht,h1,show (1:ℂ)-(-1)=2 by norm_num,s.small_char.1,mul_one] at hb
  exact hc.ne hb.symm

end Seed
end Residue
end HalfFan

end Directions.BandGap.Lift
