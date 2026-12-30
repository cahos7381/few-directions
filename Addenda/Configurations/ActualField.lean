module

public import Addenda.Configurations.ActualTest

/-!
# One real number field contains all normalized coordinates at each fixed size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Actual

open scoped Classical
open Scale Transfer Gauge Atlas
variable {ι : Type} [Fintype ι] {f : ι → ℂ} {P Q : Finset ℂ} {a b c : ℂ} {n m : ℕ}

def points (n : ℕ) : Set ℂ := ⋃ P∈fixed n, (P : Set ℂ)

theorem points_finite (n : ℕ) : (points n).Finite :=
  (fixed_finite n).biUnion fun P _ => P.finite_toSet

def entries (n : ℕ) : Set ℝ := Complex.re '' points n ∪ Complex.im '' points n

theorem entries_finite (n : ℕ) : (entries n).Finite :=
  ((points_finite n).image _).union ((points_finite n).image _)

theorem entries_algebraic (n : ℕ) (t : ℝ) (ht : t∈entries n) : IsAlgebraic ℚ t := by
  rcases ht with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
  · obtain ⟨P,hp,hz⟩ := Set.mem_iUnion₂.mp hz
    exact (fixed_algebraic hp _ hz).1
  obtain ⟨P,hp,hz⟩ := Set.mem_iUnion₂.mp hz
  exact (fixed_algebraic hp _ hz).2

def field (n : ℕ) := IntermediateField.adjoin ℚ (entries n)

theorem finite_extension (n : ℕ) : FiniteDimensional ℚ ↥(field n) := by
  let _ := (entries_finite n).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun t ht => (entries_algebraic n t ht).isIntegral

theorem in_field (hp : P∈fixed n) (hz : a∈P) : a.re∈field n ∧ a.im∈field n := by
  have ht : a∈points n := Set.mem_iUnion₂.mpr ⟨P,hp,hz⟩
  have hd := IntermediateField.subset_adjoin ℚ (entries n)
  exact ⟨hd (Or.inl ⟨a,ht,rfl⟩),hd (Or.inr ⟨a,ht,rfl⟩)⟩

theorem policy.local_coords (hp : policy P) (ha : a∈P) (hb : b∈P) (hc : c∈P)
    (h : turn a b c≠0) {z : ℂ} (hz : z∈P) :
    turn a z c / turn a b c ∈ field P.card ∧ turn a b z / turn a b c ∈ field P.card := by
  obtain ⟨h₀,h₁,hI⟩ := normal_pins h
  have ht := hp.fixed_of _ ha hb hc h₀ h₁ hI
  have he := in_field ht (mem_image_of_mem (normal a b c h) hz)
  rw [normal_re,normal_im] at he
  exact he

theorem policy.scalar (hp : policy P) (hn : 2<P.card) (ha : a∈P) (hb : b∈P)
    (hne : a≠b) {u v : ℂ} (hu : u∈P) (hv : v∈P) {t : ℝ} (he : u-v=t • (b-a)) :
    t∈field P.card := by
  have hx : ¬P ⊆ {a,b} := fun h => hn.not_ge ((card_le_card h).trans card_le_two)
  obtain ⟨c,hc,hc'⟩ := not_subset.mp hx
  simp only [mem_insert,mem_singleton,not_or] at hc'
  have hd := hp.1.turn_ne ha hb hc hne (Ne.symm hc'.1) (Ne.symm hc'.2)
  have h₁ := (hp.local_coords ha hb hc hd hu).1
  have h₂ := (hp.local_coords ha hb hc hd hv).1
  have hh : turn a u c / turn a b c - turn a v c / turn a b c = t := by
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [sub_re,sub_im,smul_re,smul_im,smul_eq_mul] at hr hi
    rw [← sub_div,div_eq_iff hd]
    simp only [turn,det,sub_re,sub_im]
    linear_combination (c.im-a.im)*hr - (c.re-a.re)*hi
  exact hh ▸ (field P.card).sub_mem h₁ h₂

end Actual

end Directions
