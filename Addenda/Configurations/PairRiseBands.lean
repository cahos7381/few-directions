module

public import Addenda.Results.JamisonThinEdge

/-!
# Three intervals of labels for two parallel geometric progressions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rise

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals


def bands (g c : ℂ) (p q : ℕ) :=
  innerRun g 1 p ∪ Shapes.tile g c (p+q-1) ∪ innerRun g c q

theorem in_bands (hu : UnitSet (twinSet g c p q)) :
    products (twinSet g c p q) ⊆ bands g c p q := by
  intro z hz
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := (mem_products hu).mp hz
  rw [bands,mem_union,mem_union,mem_first,mem_innerRun,mem_tile]
  rcases mem_twinSet.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases mem_twinSet.mp hy with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · have he : i≠j := by rintro rfl;contradiction
    exact .inl (.inl ⟨i+j,by omega,by omega,pow_add ..⟩)
  · exact .inl (.inr ⟨i+j,by omega,by rw [pow_add,mul_left_comm]⟩)
  · exact .inl (.inr ⟨i+j,by omega,by rw [pow_add,mul_assoc]⟩)
  have he : i≠j := by rintro rfl;contradiction
  exact .inr ⟨i+j,by omega,by omega,by rw [sq,pow_add,mul_mul_mul_comm]⟩

theorem band_limit (hp : 2≤p) (hq : 2≤q) (g c : ℂ) :
    (bands g c p q).card+7≤3*(p+q) := by
  have ht (c : ℂ) (l : ℕ) : (Shapes.tile g c l).card≤l :=
    card_image_le.trans (arc_card_le ..)
  have ha : (innerRun g 1 p).card≤2*p-3 := ht _ _
  have hb : (innerRun g c q).card≤2*q-3 := ht _ _
  have hc := ht c (p+q-1)
  have h₁ := card_union_le (innerRun g 1 p) (Shapes.tile g c (p+q-1))
  have h₂ := card_union_le (innerRun g 1 p ∪ Shapes.tile g c (p+q-1)) (innerRun g c q)
  unfold bands;omega

theorem twin_limit (hp : 2≤p) (hq : 2≤q) (hu : UnitSet A) (ha : A=twinSet g c p q) :
    (products A).card+7≤3*(p+q) := by
  subst A
  exact (Nat.add_le_add_right (card_le_card (in_bands hu)) _).trans (band_limit hp hq g c)

theorem rail_limit (hP : Regular P) (he : OnEllipse P) (hn : 5≤P.card)
    (hv : vacancies P i=2) : (lines P).card+7≤3*P.card := by
  obtain ⟨M,F,o⟩ := rail hP he hn hv
  unfold vacancies at hv
  obtain ⟨a,ha⟩ := exists_at (P:=P) (i:=i) (by omega)
  obtain ⟨b,hb⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  rw [card_lines,←card_codes_affine F P,←prod_card]
  have hv' {s t : ℂ} (hw : Alternating (F ∘ M) P.card s t) (hs : s≠0) (ht : t≠0) :
      (products (P.image F)).card+7≤3*P.card := by
    let p := (P.card+1)/2
    let q := P.card/2
    have h₀ : P.card=p+q := by unfold p q;omega
    have hA := o.split hw hs ht h₀ (by unfold p q;omega) (by unfold p q;omega)
    have := twin_limit (by unfold p;omega) (by unfold q;omega) o.image_unit hA
    omega
  rcases o.alternating ha hb with h|h
  · exact hv' h (label F a).ne_zero (label F b).ne_zero
  exact hv' h (label F b).ne_zero (label F a).ne_zero

end Turn.Rise

end Directions
