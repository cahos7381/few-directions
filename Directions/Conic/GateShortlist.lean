module

public import Directions.Conic.GateOpposite

/-!
# Constant-size candidate lists for the tight local condition
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def SinglePair (n : ℕ) (g s t : ℂ) :=
  (n%2=0 ∧ s=g^(n-1) ∧ (t=g^(n-3) ∨ t=g^(n-2) ∨ t=g^n ∨ t=g^(n+1))) ∨
  (n%2=1 ∧ (s=g^(n-2) ∨ s=g^(n-1) ∨ s=g^n) ∧
    (t=g^(n-2) ∨ t=g^(n-1) ∨ t=g^n))

def DoublePair (n : ℕ) (g s t : ℂ) :=
  let q := n/2
  t≠-s ∧ (
  (n%2=0 ∧ (s=-g^(q-1) ∨ (q%2=0 ∧ s=g^(q-1))) ∧
    (t=-g^(q-2) ∨ t=-g^q ∨ (q%2=1 ∧ (t=g^(q-2) ∨ t=g^q)))) ∨
  (n%2=1 ∧ (s=-g^(q-1) ∨ s=-g^q ∨ s=g^(q-1+q%2)) ∧
    (t=-g^(q-1) ∨ t=-g^q ∨ t=g^(q-1+q%2))))

theorem tight_labels (hu : UnitSet A) :
    Certificate A 2 ↔ ∃ s t, Near (products A) s t ∧
     ((Full A s ∧ Next A t) ∨ (Peak A s ∧ Peak A t)) := by
  rw [tight_iff hu]
  simp only [and_or_left,exists_or]

theorem single_test (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    Attained (arc g n) 2 ↔ ∃ s t, Near (products (arc g n)) s t ∧ SinglePair n g s t := by
  rw [attainable_iff (single_unit hg) (by rw [hd.card (unit_ne hg) (by omega)];omega),
    tight_labels (single_unit hg)]
  simp only [full_single hn hg hd,next_single hn hg hd,peak_single hn hg hd,SinglePair]
  apply exists_congr;intro s;apply exists_congr;intro t
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨⟨hp,hs⟩,-,ht⟩|⟨⟨hp,hs⟩,-,ht⟩)
    · exact .inl ⟨hp,hs,ht⟩
    exact .inr ⟨hp,hs,ht⟩
  rintro (⟨hp,hs,ht⟩|⟨hp,hs,ht⟩)
  · exact .inl ⟨⟨hp,hs⟩,hp,ht⟩
  exact .inr ⟨⟨hp,hs⟩,hp,ht⟩

theorem double_test (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) :
    Attained (doubleArc g n) 2 ↔
      ∃ s t, Near (products (doubleArc g n)) s t ∧ DoublePair n g s t := by
  have hu : UnitSet (doubleArc g n) := paired_unit hg
  rw [attainable_iff hu (by rw [double_size hn hg hd];omega),tight_labels hu]
  apply exists_congr;intro s;apply exists_congr;intro t
  apply and_congr_right
  intro h
  have hh : ((Full (doubleArc g n) s ∧ Next (doubleArc g n) t) ∨
      (Peak (doubleArc g n) s ∧ Peak (doubleArc g n) t)) → t≠-s := by
    rintro (⟨hs,ht⟩|⟨hs,ht⟩) rfl <;> exact double_anti hn hg hd hs.1 ht.1 h
  simp only [full_double hn hg hd,next_double hn hg hd,peak_double hn hg hd] at hh ⊢
  unfold DoublePair
  dsimp only
  have h₁ : (n/2)%2=0 → (n/2)%2≠1 := by omega
  have h₂ : s=-g^(n/2-1) → t=g^(n/2-1) → t=-s := by intro ha hb;rw [ha,hb,neg_neg]
  constructor
  · intro hx
    have he := hh hx
    refine ⟨he,?_⟩
    rcases hx with ⟨⟨hp,hs⟩,-,ht⟩|⟨⟨hp,hs⟩,-,ht⟩
    · refine .inl ⟨hp,hs,?_⟩
      rcases ht with h|h|⟨hq,h|h|h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨hq,.inl h⟩)
      · rcases hs with e|⟨e,-⟩
        · exact (he (h₂ e h)).elim
        exact (h₁ e hq).elim
      exact .inr (.inr ⟨hq,.inr h⟩)
    exact .inr ⟨hp,hs,ht⟩
  rintro ⟨-,⟨hp,hs,ht⟩|⟨hp,hs,ht⟩⟩
  · refine .inl ⟨⟨hp,hs⟩,hp,?_⟩
    rcases ht with h|h|⟨hq,h|h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨hq,.inl h⟩)
    exact .inr (.inr ⟨hq,.inr (.inr h)⟩)
  exact .inr ⟨⟨hp,hs⟩,hp,ht⟩

end Turn.Shapes

end Directions
