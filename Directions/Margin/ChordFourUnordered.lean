module

public import Directions.Margin.ChordFourLaw
public import Mathlib.Data.Sym.Sym2

/-!
# Counting unordered pairs in the symmetric square
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord.Four

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

open Turn Turn.Petals Jet RimSpectrum Wiring.Sectors
variable {G A : Finset ℂ}

open Universal hiding frequency frequency_bounds FrequencyLaw frequency_principal principal_frequency_law conic_frequency_law uniform_frequency_law


def forget (p : ℂ × ℂ) := Sym2.mk p.1 p.2

def unordered (P : Finset ℂ) (r : ℝ) := (edges P r).image forget

theorem mem_unordered :
    Sym2.mk x y ∈ unordered P r ↔ x ∈ P ∧ y ∈ P ∧ x ≠ y ∧ ‖x-y‖ = r := by
  constructor
  · intro hi
    obtain ⟨⟨z,w⟩,he,hh⟩ := mem_image.mp hi
    change Sym2.mk z w = Sym2.mk x y at hh
    rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_edges.mp he
    obtain ⟨hz,hw,hn,hl⟩ := mem_edges.mp he
    exact ⟨hw,hz,Ne.symm hn,(norm_sub_rev _ _).trans hl⟩
  intro he
  exact mem_image.mpr ⟨(x,y),mem_edges.mpr he,rfl⟩

theorem fibre_count {p : Sym2 ℂ} (hp : p ∈ unordered P r) :
    ((edges P r).filter fun w => forget w = p).card = 2 := by
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hy,hn,hl⟩ := mem_edges.mp he
  have hr : (y,x) ∈ edges P r :=
    mem_edges.mpr ⟨hy,hx,Ne.symm hn,(norm_sub_rev _ _).trans hl⟩
  have eq : ((edges P r).filter fun w => forget w = forget (x,y)) = {(x,y),(y,x)} := by
    ext ⟨u,v⟩
    constructor
    · intro hw
      have h : Sym2.mk u v = Sym2.mk x y := (mem_filter.mp hw).2
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    intro hw
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hw
    rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_filter.mpr ⟨he,rfl⟩
    exact mem_filter.mpr ⟨hr,Sym2.eq_swap⟩
  rw [eq,card_pair (by intro h; exact hn (Prod.mk.inj h).1)]

theorem count_twice (P : Finset ℂ) (r : ℝ) :
    (edges P r).card = 2 * (unordered P r).card := by
  calc
    _ = ∑ p ∈ unordered P r, ((edges P r).filter fun w => forget w = p).card :=
      card_eq_sum_card_image _ _
    _ = ∑ _p ∈ unordered P r, 2 := sum_congr rfl (fun _ h => fibre_count h)
    _ = _ := by simp [Nat.mul_comm]

end Chord.Four

end Directions
