module

public import Directions.Conic.WireBarrier

/-!
# Two paths through an edge and a filled strip
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}


variable {f g : ℕ → ℝ} {u₁ u₂ : ℝ} {L : ℂ → ℝ} {Q R : ℕ → ℂ}

/-- Projected gaps are positive and the central gap does not have a strict
minimum in the comparison with the two outer gaps. -/
def Clear (f : ℕ → ℝ) :=
  0<dif f 7 → Asc f ∧ (dif f 0≤dif f 7 ∨ dif f 14≤dif f 7)

theorem Clear.five (hc : Clear f) (hg : Asc g)
    (hr : Rec (dif f) u₁ 14) (hr' : Rec (dif g) u₂ 14) (hu : u₂≤u₁)
    (h₇ : f 7=g 7) (h₈ : f 8=g 8) :
    ∃ a : ℕ, a+4≤15 ∧ ∀ i : ℕ, i≤4 → g 0 ≤ f (a+i) ∧ f (a+i) ≤ g 15 := by
  have hd : 0<dif f 7 := by
    change 0<f 8-f 7
    rw [h₇,h₈]
    exact hg 7 (by decide)
  obtain ⟨hf,hh⟩ := hc hd
  rcases hh with h|h
  · have he := hf.flip.compare hg.flip (flip_rec hr) (flip_rec hr') hu
      (congrArg Neg.neg h₈) (congrArg Neg.neg h₇)
      (by rw [flip_dif _ (by decide),flip_dif _ (by decide)]; exact h)
    have ha : g 0 ≤ f 4 := neg_le_neg_iff.mp he
    refine ⟨4,by decide,fun i hi => ⟨ha.trans ?_,?_⟩⟩
    · rcases eq_or_ne i 0 with rfl|hne
      · exact le_rfl
      exact (hf.less (by omega) (by omega)).le
    · refine le_trans ?_ (h₈.le.trans (hg.less (by decide : 8<15) le_rfl).le)
      rcases eq_or_ne i 4 with rfl|hne
      · exact le_rfl
      exact (hf.less (by omega) (by omega)).le
  have he := hf.compare hg hr hr' hu h₇ h₈ h
  refine ⟨7,by decide,fun i hi => ⟨?_,le_trans ?_ he⟩⟩
  · refine ((hg.less (by decide : 0<7) (by decide)).le.trans h₇.ge).trans ?_
    rcases eq_or_ne i 0 with rfl|hne
    · exact le_rfl
    exact (hf.less (by omega) (by omega)).le
  · rcases eq_or_ne i 4 with rfl|hne
    · exact le_rfl
    exact (hf.less (by omega) (by omega)).le

def Strip (P Y : Finset ℂ) (L : ℂ → ℝ) (R : ℕ → ℂ) :=
  Asc (L ∘ R) ∧ ∀ x ∈ P, L (R 0) ≤ L x → L x ≤ L (R 15) → x∈Y

theorem Strip.identify (hg : General P) (hx : Full P X) (hy : Full P Y)
    (hq : ∀ i≤15, Q i∈X) (hi : ∀ i≤15, ∀ j≤15, Q i=Q j → i=j)
    (hs : Strip P Y L R) (hc : Clear (L ∘ Q))
    (hr : Rec (dif (L ∘ Q)) u₁ 14) (hr' : Rec (dif (L ∘ R)) u₂ 14) (hu : u₂≤u₁)
    (h₇ : Q 7=R 7) (h₈ : Q 8=R 8) : X=Y := by
  obtain ⟨a,ha,he⟩ := hc.five hs.1 hr hr' hu (congrArg L h₇) (congrArg L h₈)
  let A := (range 5).image fun i => Q (a+i)
  have hii : Set.InjOn (fun i => Q (a+i)) ↑(range 5) := by
    intro i hi' j hj' hij
    have hm := mem_range.mp hi'
    have hn := mem_range.mp hj'
    exact Nat.add_left_cancel (hi _ (by omega : a+i≤15) _ (by omega : a+j≤15) hij)
  have hh : A ⊆ X∩Y := by
    intro x hz
    obtain ⟨i,h',rfl⟩ := mem_image.mp hz
    have hu := mem_range.mp h'
    have hm := hq (a+i) (by omega)
    exact mem_inter.mpr ⟨hm,hs.2 _ (hx.sub hm) (he i (by omega)).1 (he i (by omega)).2⟩
  apply hx.same hg hy
  exact le_trans (by unfold A;rw [card_image_of_injOn hii,card_range]) (card_le_card hh)

end Wiring

end Directions
