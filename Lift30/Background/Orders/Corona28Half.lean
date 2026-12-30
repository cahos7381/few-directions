module

public import Lift30.Background.Orders.Corona28Edge

/-!
# The first defective configuration

At ratio 2−1/(2t−1), an incomplete product forces t−1 whole
regular h-gons and one regular h/2-gon in an endpoint class.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P A : Finset ℂ} {h t : ℕ} {e : ℝ} {a : ℂ}

theorem one_orbit (hu : UnitSet A) (ha : a∈A) (he : (A*A).card=A.card) :
    A = lift A.card {a^A.card} := by
  have hn : A.Nonempty := ⟨a,ha⟩
  have hp := card_pos.mpr hn
  obtain ⟨h,h₁,h₂,ho⟩ := mixed hu hu hn hn (by omega)
  have hh : h=A.card := by omega
  subst h
  exact eq_of_subset_of_card_le (ho.subset ha hp) (by
    rw [card_lift hp (singleton_unit (hu _ ha) _),card_singleton,one_mul])

namespace Common

variable (o : Common P h)
include o

theorem half_data (hn : fill (P*P) h ≠ P*P)
    (heq : (4*classes P-3)*P.card=(2*classes P-1)*(P*P).card)
    (he : e∈P.image phase) (hmin : ∀ x∈P.image phase, (cell P e).card≤(cell P x).card) :
    2*(cell P e).card=h ∧ (cell P e * cell P e).card=(cell P e).card ∧
    P.card+h=(cell P e).card+classes P*h := by
  have h₁ := o.sparse hn he hmin
  have h₂ := o.cell_limit he
  have h₃ := o.product_limit he hmin
  rw [o.product_completion_card,Nat.sub_mul,one_mul,mul_assoc] at h₃
  have h₄ := right_size (cell_unit o.unit _) (cell_nonempty.mpr he) (cell P e)
  have h₅ := (o.second_eq hn).mp heq
  omega

theorem rest_full (he : e∈P.image phase) (hc : P.card+h=(cell P e).card+classes P*h) :
    fill P h \ P = fill (cell P e) h \ cell P e := by
  symm
  refine eq_of_subset_of_card_le (cell_gaps o.unit o.pos e) ?_
  have h₁ := card_sdiff_add_card_eq_card (fill_sub o.pos (cell P e))
  have h₂ := card_sdiff_add_card_eq_card (fill_sub o.pos P)
  rw [(o.orbit e he).filled_card (cell_unit o.unit _) o.pos (cell_nonempty.mpr he)] at h₁
  rw [o.completion_card] at h₂
  omega

theorem half (hn : fill (P*P) h ≠ P*P)
    (heq : (4*classes P-3)*P.card=(2*classes P-1)*(P*P).card) :
    ∃ (a g:ℂ) (b:ℕ), Track P a g ∧ 0<b ∧ h=2*b ∧
      cell P (phase a)=lift b {a^b} ∧
      P=((layers g h (classes P)).image (a*·) \ lift h {a^h}) ∪ lift b {a^b} := by
  obtain ⟨e,he,hmin⟩ := o.least
  obtain ⟨a,g,w,rfl⟩ := (o.edge hn he hmin).track o he
  obtain ⟨hb,hb',hc⟩ := o.half_data hn heq he hmin
  have ha : a∈cell P (phase a) := mem_cell.mpr ⟨w.start,rfl⟩
  have ho := one_orbit (cell_unit o.unit _) ha hb'
  refine ⟨a,g,_,w,card_pos.mpr (cell_nonempty.mpr he),hb.symm,ho,?_⟩
  rw [←w.layers_fill o,←ho,←(o.orbit _ he).filled o.pos ha]
  have hr := o.rest_full he hc
  have hs := fill_sub o.pos P
  have ht : cell P (phase a) ⊆ P := cell_subset
  ext z
  rw [mem_union,mem_sdiff]
  have hh := Finset.ext_iff.mp hr z
  rw [mem_sdiff,mem_sdiff] at hh
  exact ⟨fun hz => by
    by_cases he' : z∈fill (cell P (phase a)) h
    · right
      by_contra hnp
      exact (hh.mpr ⟨he',hnp⟩).2 hz
    exact .inl ⟨hs hz,he'⟩,
    fun hz => hz.elim (fun he' => by
      by_contra hnp
      exact he'.2 (hh.mp ⟨he'.1,hnp⟩).1) (fun he' => ht he')⟩

end Common

end Directions.Corona
