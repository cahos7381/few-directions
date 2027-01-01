/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Orders.ExampleIndependent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Examples
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

/-- The vertical axis carries one point per prescribed ratio. The horizontal row
at height one supplies the anchor and any number of additional points. -/
def foot (u : ℂ) : Point := (0,u⁻¹)
def row (i : ℕ) : Point := ((i:ℂ)+1,1)

def template (U : Finset ℂ) (m : ℕ) : Finset Point :=
  U.image foot ∪ (range m).image row

theorem mem_foot (h : u ∈ U) (m : ℕ) : foot u ∈ template U m :=
  mem_union_left _ (mem_image_of_mem _ h)

theorem mem_row (U : Finset ℂ) {i : ℕ} (h : i < m) : row i ∈ template U m :=
  mem_union_right _ (mem_image_of_mem _ (mem_range.mpr h))

theorem card (U : Finset ℂ) (m : ℕ) : (template U m).card = U.card + m := by
  have h₁ : Function.Injective foot := by
    intro u v h
    exact inv_inj.mp (Prod.mk.inj h).2
  have h₂ : Function.Injective row := by
    intro i j h
    have h' : (i:ℂ) = j := add_right_cancel (Prod.mk.inj h).1
    exact_mod_cast h'
  have hd : Disjoint (U.image foot) ((range m).image row) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    obtain ⟨i,_,hi⟩ := mem_image.mp hz'
    have he : (i:ℂ)+1 = 0 := (Prod.mk.inj hi).1
    exact Nat.succ_ne_zero i (by exact_mod_cast he)
  rw [template,card_union_of_disjoint hd,card_image_of_injective _ h₁,
    card_image_of_injective _ h₂,card_range]

theorem ratios (U : Finset ℂ) (m : ℕ) (z : Point) (hz : z ∈ template U m) :
    (row 0).2/z.2 = 1 ∨ (row 0).2/z.2 ∈ U := by
  rcases mem_union.mp hz with h|h
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact Or.inr (by simpa [row,foot] using hu)
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact Or.inl (by simp [row])

theorem realizes (hu : u ∈ U) (m : ℕ) :
    ∃ z ∈ template U m, (row 0).2/z.2 = u :=
  ⟨_,mem_foot hu m,by simp [row,foot]⟩

theorem real (hi : ∀ u ∈ U, u.im = 0) (m : ℕ) : RealModel.RealTemplate (template U m) := by
  intro z hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    simp [foot,Complex.inv_im,hi _ hu]
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simp [row]

theorem pos (hp : ∀ u ∈ U, 0 < u.re) (m : ℕ) :
    ∀ z ∈ template U m, 0 < z.2.re := by
  intro z hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    have hn : u ≠ 0 := by intro h; have := hp u hu; simp [h] at this
    exact (Complex.inv_re u).symm ▸ div_pos (hp u hu) (Complex.normSq_pos.mpr hn)
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  simp [row]

theorem triangle (hm : 0 < m) (hc : 3 ≤ U.card+m) (h : ∃ u ∈ U, Infinite u) :
    ∃ p ∈ template U m, ∃ z ∈ template U m, ∃ w ∈ template U m, determinant p z w ≠ 0 := by
  refine ⟨row 0, mem_row U hm, ?_⟩
  by_cases hh : 1 < U.card
  · obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hh
    refine ⟨foot u,mem_foot hu _,foot v,mem_foot hv _,?_⟩
    rw [show determinant (row 0) (foot u) (foot v) = u⁻¹-v⁻¹ by
      simp only [determinant,row,foot]; push_cast; ring]
    exact sub_ne_zero.mpr (fun h => hn (inv_inj.mp h))
  obtain ⟨u,hu,hi⟩ := h
  refine ⟨row 1,mem_row U (by omega),foot u,mem_foot hu _,?_⟩
  rw [show determinant (row 0) (row 1) (foot u) = u⁻¹-1 by
    simp only [determinant,row,foot]; push_cast; ring]
  exact sub_ne_zero.mpr (fun h => hi.ne_one (inv_eq_one.mp h))

theorem admissible (hm : 0 < m) (hc : 3 ≤ U.card+m) (hp : ∀ u ∈ U, 0 < u.re)
    (h : ∃ u ∈ U, Infinite u) : Admissible (template U m) := by
  refine ⟨?_,?_,triangle hm hc h⟩
  · intro z hz he
    have := pos hp m z hz
    simp [he] at this
  obtain ⟨u,hu,hi⟩ := h
  obtain ⟨z,hz,he⟩ := realizes hu m
  exact ⟨row 0,mem_row U hm,z,hz,he.symm ▸ hi⟩

end Examples

end ComplexGap


end Directions.Critical
