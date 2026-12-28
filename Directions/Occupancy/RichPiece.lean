module

public import Directions.Occupancy.TenthFraction

/-!
# A large irreducible piece of a quadratic trace
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich

open Directions.ST Loose

theorem residual_line (hi : Set.InjOn re ↑Y) (hz : z ≠ 0) (hy : 1 < Y.card)
    (hs : ∀ p ∈ Y, residual z l p = 0)
    (he : ∀ p, eval p z = (p.im-ST.val l p.re)*residual z l p) :
    ∃ m : ℂ, ∀ p ∈ Y, Hit m p := by
  have h₂ : z 2 ≠ 0 := by
    intro h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hy
    have hn : x.re ≠ y.re := fun e => hxy (hi hx hy e)
    have ha := hs x hx
    have hb := hs y hy
    simp [Loose.residual,h] at ha hb
    have hv : z 1 = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
      linear_combination ha-hb
    have hw : z 4=0 := by simpa [hv] using ha
    have hx (t : ℂ) : eval t z = 0 := by rw [he];simp [Loose.residual,h,hv,hw]
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := quadValue_zero (a := z 0) (b := z 1) (c := z 2)
      (d := z 3) (e := z 4) (f := z 5) hx
    exact hz (by funext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃,h₄,h₅])
  refine ⟨⟨-(z 1+z 2*l.re)/z 2,(z 4-z 2*l.im)/z 2⟩,?_⟩
  intro p hp
  have ha := hs _ hp
  unfold Loose.residual at ha
  change -(z 1+z 2*l.re)/z 2*p.re-(z 4-z 2*l.im)/z 2=p.im
  field_simp
  linear_combination -ha

theorem majority (hi : Set.InjOn re ↑X) (hz : z ≠ 0) (he : ∀ p ∈ X, eval p z=0)
    (hg : ¬ General X) : ∃ l : ℂ, X.card ≤ 2*(X.filter (Hit l)).card := by
  obtain ⟨l,hl⟩ := line_triple hi hg
  by_cases h : X.card ≤ 2*(X.filter (Hit l)).card
  · exact ⟨_,h⟩
  let Y := X.filter fun p => ¬Hit l p
  have hc : (X.filter (Hit l)).card+Y.card=X.card := card_filter_add_card_filter_not ..
  have hsub : Y ⊆ X := filter_subset ..
  have hf := Loose.factor he hl
  have hr (p) (hp : p ∈ Y) : residual z l p = 0 := by
    have ht := he _ (hsub hp)
    rw [hf] at ht
    exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr (Ne.symm (mem_filter.mp hp).2))
  obtain ⟨m,hm⟩ := residual_line (hi.mono (coe_subset.mpr hsub)) hz (by omega) hr hf
  have ha := card_le_card (show Y ⊆ X.filter (Hit m) from fun p hp => mem_filter.mpr ⟨hsub hp,hm _ hp⟩)
  exact ⟨m,by omega⟩


/-- The two kinds of traces that may be counted by an unweighted incidence bound.
    Five or more points in a general quadratic trace force a genuine conic. -/
def trace (O Y : Finset ℂ) : Prop :=
  (General Y ∧ ∃ z : Coeff, z ≠ 0 ∧ Y = locus O z) ∨ ∃ l, Y=O.filter (Hit l)

structure Piece (O : Finset ℂ) (z : Coeff) (X Y : Finset ℂ) : Prop where
  kind : trace O Y
  zero : ∀ p ∈ Y, eval p z = 0
  large : X.card ≤ 2*(X ∩ Y).card

theorem choose_piece (hi : Set.InjOn re ↑O) (hz : z ≠ 0) (he : ∀ p ∈ X, eval p z=0)
    (hs : X ⊆ O) (hc : 10 ≤ X.card) : ∃ Y, Piece O z X Y := by
  have hx := hi.mono (coe_subset.mpr hs)
  by_cases hg : General X
  · have ha : X ⊆ locus O z := fun _ h => mem_filter.mpr ⟨hs h,he _ h⟩
    have ht : General (locus O z) := by
      by_contra hn
      have hb := Loose.four (hi.mono (coe_subset.mpr (locus_subset O z)))
        (fun _ h => (mem_filter.mp h).2) hz hn hg he
      omega
    exact ⟨locus O z,Or.inl ⟨ht,z,hz,rfl⟩,fun _ h => (mem_filter.mp h).2,
      by rw [inter_eq_left.mpr ha];omega⟩
  obtain ⟨l,hl⟩ := majority hx hz he hg
  have hf := Loose.factor he (show 2 < (X.filter (Hit l)).card by omega)
  refine ⟨O.filter (Hit l),Or.inr ⟨l,rfl⟩,?_,?_⟩
  · intro p hp
    rw [hf,show ST.val l p.re=p.im from (mem_filter.mp hp).2,sub_self,zero_mul]
  apply hl.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  exact mem_inter.mpr ⟨hp,mem_filter.mpr ⟨hs hp,ht⟩⟩

end Rich

end Views

end Directions
