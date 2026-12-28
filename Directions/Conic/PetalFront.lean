module

public import Directions.Conic.PetalCut

/-!
# Each missing predecessor of a full orbit costs a whole layer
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


def starts (X : Finset ℂˣ) (d : ℂˣ) := X.filter (fun x => x/d∉X)

theorem starts_bound (A : Finset ℂˣ) (s t : ℂˣ) :
    (starts A (t/s)).card≤(defect A s).card+(defect A t).card := by
  have he : starts A (t/s)=A.filter fun x => s/(t/x)∉A := by
    ext x
    simp [starts,div_eq_mul_inv,mul_left_comm]
  rw [he,add_comm]
  exact exceptions A t s

theorem starts_mono (hs : A⊆X) :
    (starts X d).card≤(starts A d).card+(X.card-A.card) := by
  have he : starts X d ⊆ starts A d ∪ (X \ A) := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    by_cases ha : x∈A
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,fun h => ht (hs h)⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,ha⟩)
  have hl := (card_le_card he).trans (card_union_le ..)
  rwa [card_sdiff_of_subset hs] at hl

namespace Completion
variable (o : Completion A H X)
include o

theorem starts_pos (hc : Crosses (A*A) s d) (hb : H.card<(A*A).card) :
    (starts X d).Nonempty := by
  by_contra hn
  apply o.no_cycle hc hb (Subset.refl X) _ (o.nonempty.mono o.contain)
  exact fun x hx => by_contra fun h => hn ⟨x,mem_filter.mpr ⟨hx,h⟩⟩

theorem starts_orbit (hx : x∈starts X d) : translate x H⊆starts X d := by
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  intro y hy
  refine mem_filter.mpr ⟨o.orbit hx hy,fun he => hn ?_⟩
  obtain ⟨z,hz,rfl⟩ := mem_translate_iff.mp hy
  have hf := o.orbit he (mem_translate (o.group.inv_mem hz))
  rwa [mul_div_right_comm,mul_inv_cancel_right] at hf

theorem lower (hc : Crosses (A*A) s d) (hb : H.card<(A*A).card) :
    H.card≤(starts X d).card := by
  obtain ⟨x,hx⟩ := o.starts_pos hc hb
  simpa using card_le_card (o.starts_orbit hx)

theorem excess (hc : Crosses (A*A) s (t/s)) (hb : H.card<(A*A).card) :
    2*A.card+(X.card-A.card)≤(A*A).card+(defect A s).card+(defect A t).card := by
  have := o.lower hc hb
  have := starts_mono (d:=t/s) o.contain
  have := starts_bound A s t
  have := o.balance
  have := card_le_card o.contain
  omega

theorem unique (hx : x∈starts X d) (hl : (starts X d).card<2*H.card) :
    starts X d=translate x H := by
  refine Subset.antisymm ?_ (o.starts_orbit hx)
  intro y hy
  by_contra he
  have hne : translate y H≠translate x H :=
    fun hh => he (hh.subset (self_mem_translate o.group.one_mem))
  have hc := card_le_card (union_subset (o.starts_orbit hy) (o.starts_orbit hx))
  rw [card_union_of_disjoint (o.group.disjoint_of_ne hne),card_translate,card_translate] at hc
  omega

end Completion

end Turn.Petals

end Directions
