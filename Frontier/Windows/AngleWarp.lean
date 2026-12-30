/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleDensity

/-!
# A local test transferred through a moving observer
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)} {g : Test}

def fan (E : Finset (ℂ × ℂ)) (x : ℂ) := E.filter fun e => e.1 = x

def rare (E : Finset (ℂ × ℂ)) (P : Finset ℂ) (q : ℕ) :=
  E.filter fun e => ∃ R ≤ (lines P).card,
    q*((fan E e.1).filter fun f => Close R (tick P e.1 e.2) (tick P f.1 f.2)).card < R

theorem rare_size (he : E ⊆ P.offDiag) (q : ℕ) :
    q*(rare E P q).card ≤ 2*P.card*(lines P).card := by
  have h : (rare E P q).filter (fun e => e.1 ∈ P) = rare E P q := by
    apply filter_true_of_mem
    intro e hh
    exact (mem_offDiag.mp (he (mem_filter.mp hh).1)).1
  calc
    _ = q*∑ x ∈ P, (fan (rare E P q) x).card := by
      unfold fan
      rw [sum_card_fiberwise_eq_card_filter,h]
    _ ≤ ∑ _ ∈ P, 2*(lines P).card := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      have h' (e) (hh : e ∈ fan E x) : tick P e.1 e.2 ≤ (lines P).card := by
        obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (he (mem_filter.mp hh).1)
        have ht : Wiring.Edge P (tick P e.1 e.2) e.1 e.2 := ⟨hx,hy,hne,rfl⟩
        rw [card_lines]
        exact ht.bound.le.trans card_image_le
      apply le_trans _ (rare_bound (fan E x) (fun e => tick P e.1 e.2) h' q)
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro e hh
      obtain ⟨hh,he'⟩ := mem_filter.mp hh
      obtain ⟨hh,hg⟩ := mem_filter.mp hh
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨hh,he'⟩,?_⟩
      rwa [←he']
    _ = _ := by rw [sum_const,smul_eq_mul];ring

/-- The same target relation may be used for all observations in the fan
of a source. A smaller relation than the complete fan is allowed. -/
def Pass (g : Test) (P : Finset ℂ) (S T : ℕ) (E : Finset (ℂ × ℂ)) :=
  ∀ e ∈ E, ∃ u ∈ P, length P (e.1,u) e.2*T ≤ (lines P).card ∧
    ∀ p, (e.1,p) ∈ E →
      Close (length P (e.1,u) e.2*T) (tick P e.1 e.2) (tick P e.1 p) →
      (e.1,u) ∈ g (sector P S p (tick P p e.1/S))

abbrev Transfer (g : Test) (P : Finset ℂ) (S : ℕ) := Pass g P S S

theorem Pass.mono {Y : Finset (ℂ × ℂ)} (h : Pass g P S T E) (hy : Y ⊆ E) :
    Pass g P S T Y := by
  intro e he
  obtain ⟨u,hu,ht,hg⟩ := h _ (hy he)
  exact ⟨u,hu,ht,fun p hp => hg p (hy hp)⟩

theorem Pass.many (h : Pass g P S T E) (he : ∀ e ∈ E, Short P K e)
    (hl : ∀ e ∈ E, ¬Crowded P S C e.swap) (hh : e ∈ E) (hn : e ∉ rare E P q) :
    ∃ u ∈ P, length P (e.1,u) e.2*T ≤ q*eyes g P S C (e.1,u) := by
  obtain ⟨u,hu,ht,hg⟩ := h _ hh
  let R := length P (e.1,u) e.2*T
  let H := (fan E e.1).filter fun f => Close R (tick P e.1 e.2) (tick P f.1 f.2)
  have hr : R ≤ q*H.card :=
    le_of_not_gt fun h => hn (mem_filter.mpr ⟨hh,R,ht,h⟩)
  refine ⟨u,hu,hr.trans (Nat.mul_le_mul_left _ ?_)⟩
  unfold eyes
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,p⟩ hf
    obtain ⟨hf,hs⟩ := mem_filter.mp hf
    obtain ⟨hf,hx⟩ := mem_filter.mp hf
    dsimp only at hx
    subst x
    exact mem_filter.mpr ⟨(mem_offDiag.mp (he _ hf).1).2.1,
      sighting (he _ hf) (hl _ hf) (hg p hf hs)⟩
  intro a ha b hb hh
  exact Prod.ext (((mem_filter.mp (mem_filter.mp ha).1).2).trans
    ((mem_filter.mp (mem_filter.mp hb).1).2).symm) hh

end Directions.BandGap.Lift.Angles
