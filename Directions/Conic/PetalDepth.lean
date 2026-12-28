module

public import Directions.Conic.PetalParameters

/-!
# No backward string can visit a completed layer twice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


namespace Completion
variable (o : Completion A H X)
include o

theorem stops (hc : Crosses (A*A) s d) (hb : H.card<(A*A).card)
    (hx : x∈X) : ∃ l : ℕ, x/d^l∉X := by
  by_contra! hh
  let C := X.filter fun z => ∃ j : ℕ, x/d^j=z
  refine o.no_cycle hc hb (show C⊆X from filter_subset ..) ?_
    ⟨x,mem_filter.mpr ⟨hx,0,by simp⟩⟩
  intro z hz
  obtain ⟨-,i,rfl⟩ := mem_filter.mp hz
  rw [←div_mul_eq_div_div,←pow_succ]
  exact mem_filter.mpr ⟨hh _,_,rfl⟩

theorem short (hx : x/d^l∉X) (hr : ∀ j<l, x/d^j∈X) :
    l≤(phases H.card A).card := by
  let Z := fun i : ℕ => power H.card (x/d^i)
  have hs : (range l).image Z ⊆ phases H.card A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,v,hv,he⟩ := mem_mul.mp (o.fill.subset (hr _ (mem_range.mp hi)))
    exact mem_image.mpr ⟨y,hy,((power_eq o.group).mpr (he ▸ mem_translate hv)).symm⟩
  have hu (i j : ℕ) (hij : i<j) (hj : j<l) (he : Z i=Z j) : False := by
    have hw : x/d^l∈translate (x/d^(i+(l-j))) H := by
      rw [←power_eq o.group]
      have hj' : l=j+(l-j) := (Nat.add_sub_of_le hj.le).symm
      nth_rw 1 [hj']
      rw [pow_add,pow_add,div_mul_eq_div_div,div_mul_eq_div_div]
      simp only [div_eq_mul_inv _ (d^(l-j)),map_mul]
      exact congrArg (· * power H.card (d^(l-j))⁻¹) he.symm
    exact hx (o.orbit (hr _ (by omega)) hw)
  have hi : Set.InjOn Z ↑(range l) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (hu i j h (mem_range.mp hj) he).elim
    · exact h
    exact (hu j i h (mem_range.mp hi) he.symm).elim
  have := card_le_card hs
  rwa [card_image_of_injOn hi,card_range] at this

end Completion

namespace Completion
variable (o : Completion A H X)
include o

theorem cover (hc : Crosses (A*A) s d) (hb : H.card<(A*A).card) :
    A ⊆ (range (phases H.card A).card).image (fun i => d^i) * starts A d := by
  intro x hx
  have hs := o.stops hc hb (o.contain hx)
  have ht := o.short (Nat.find_spec hs) (fun j hj => not_not.mp (Nat.find_min hs hj))
  have ha : ∃ i : ℕ, x/d^i∉A := ⟨Nat.find hs,fun h => Nat.find_spec hs (o.contain h)⟩
  have h₁ : Nat.find ha≤Nat.find hs := Nat.find_min' ha (fun h => Nat.find_spec hs (o.contain h))
  have h₂ : 0<Nat.find ha := by
    by_contra! hh
    have := Nat.find_spec ha
    rw [Nat.eq_zero_of_le_zero hh,pow_zero,div_one] at this
    exact this hx
  let j := Nat.find ha-1
  have hj : j+1=Nat.find ha := by unfold j;omega
  have h₃ : x/d^j∈starts A d := by
    refine mem_filter.mpr ⟨not_not.mp (Nat.find_min ha (show j<Nat.find ha by omega)),?_⟩
    rw [←div_mul_eq_div_div,←pow_succ,hj]
    exact Nat.find_spec ha
  exact mem_mul.mpr ⟨_,mem_image_of_mem _ (mem_range.mpr
    (show j<(phases H.card A).card by omega)),_,h₃,mul_div_cancel ..⟩

theorem length_bound (hc : Crosses (A*A) s (t/s)) (hb : H.card<(A*A).card) :
    A.card≤(phases H.card A).card*((defect A s).card+(defect A t).card) := by
  refine (card_le_card (o.cover hc hb)).trans (card_mul_le.trans (Nat.mul_le_mul ?_
    (starts_bound A s t)))
  exact card_image_le.trans_eq (card_range _)

end Completion

end Turn.Petals

end Directions
