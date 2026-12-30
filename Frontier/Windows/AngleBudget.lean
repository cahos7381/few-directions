/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleGrid

/-!
# Bookkeeping for the five discarded categories
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)}

theorem budget {α : Type*} [DecidableEq α] {U V W X Y Z A : Finset α}
    (hs : U ⊆ V ∪ W ∪ X ∪ Y ∪ Z ∪ A)
    (hv : q*V.card ≤ n) (hw : q*W.card ≤ n) (hx : q*X.card ≤ n)
    (hy : q*Y.card ≤ n) (hz : q*Z.card ≤ n) (ha : q*A.card ≤ n) :
    q*U.card ≤ 6*n := by
  have hu := (card_le_card hs).trans (card_union_le ..)
  have hm : U.card ≤ V.card+W.card+X.card+Y.card+Z.card+A.card := by
    have h₁ := card_union_le V W
    have h₂ := card_union_le (V ∪ W) X
    have h₃ := card_union_le (V ∪ W ∪ X) Y
    have h₄ := card_union_le (V ∪ W ∪ X ∪ Y) Z
    omega
  have h := Nat.mul_le_mul_left q hm
  simp only [mul_add] at h
  omega

theorem rich_charge (hq : 0 < q) (hb : LineBound P B) (hs : 18*q*B ≤ P.card) :
    q*(Rich.richPairs P (2304*q)).card ≤ P.card^2 := by
  have h := Rich.richPairs_size hb (show 0 < 2304*q by positivity)
  have h' := Nat.mul_le_mul_right P.card hs
  linarith only [h,h']

theorem fee {d : ℕ} (hs : 0 < S)
    (he : E.card*S ≤ K*d*n^2) (hd : q*K*d ≤ S) : q*E.card ≤ n^2 := by
  apply Nat.le_of_mul_le_mul_right _ hs
  calc
    q*E.card*S ≤ q*(K*d*n^2) := by rw [mul_assoc];exact Nat.mul_le_mul_left _ he
    _ = n^2*(q*K*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hd

theorem cost (hq : 0 < q) (hc : Rank.Projection.Clean P) (hb : LineBound P B)
    (hd : (lines P).card ≤ D*P.card) (hs : 0 < S) (hn : S*S ≤ P.card)
    (hk : K = 2304*q) (hc' : C = q*K) (hb' : 18*q*B ≤ P.card)
    (hf : q*(K*(D+1))*(waste P.card+2*L) ≤ S)
    (hgrid : ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Regular P S K C L R e) → q*E.card ≤ P.card^2) :
    q*(witnesses P L R).card ≤ 6*P.card^2 := by
  let X := (witnesses P L R).filter (Short P K)
  let A := X.filter fun e => border S L (tick P e.1 e.2)
  let W := X.filter fun e => failure P S (tick P e.1 e.2/S) e.1
  let Y := X.filter (Heavy P S C)
  let Z := X.filter fun e => Heavy P S C e.swap
  let G := X.filter (Regular P S K C L R)
  have hu : witnesses P L R ⊆ Rich.richPairs P K ∪ A ∪ W ∪ Y ∪ Z ∪ G := by
    intro e h
    simp only [mem_union]
    by_cases ht : K ≤ Rich.occupancy P e.1 e.2
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨(mem_filter.mp h).1,ht⟩)))))
    have he : Short P K e := ⟨(mem_filter.mp h).1,lt_of_not_ge ht⟩
    have hx : e ∈ X := mem_filter.mpr ⟨h,he⟩
    by_cases ha : border S L (tick P e.1 e.2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hx,ha⟩)))))
    by_cases hw : failure P S (tick P e.1 e.2/S) e.1
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hx,hw⟩))))
    by_cases hy : Heavy P S C e
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hx,hy⟩)))
    by_cases hz : Heavy P S C e.swap
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hx,hz⟩))
    exact Or.inr (mem_filter.mpr ⟨hx,h,he,ha,hw,hy,hz⟩)
  have hh (e) (h : e ∈ X) := (mem_filter.mp h).2
  have hn' := (Nat.le_mul_of_pos_right S hs).trans hn
  have h₁ : q*(K*(D+1))*(2*L) ≤ S :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans hf
  have h₂ : q*(K*(D+1))*waste P.card ≤ S :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans hf
  have h₃ {H : Finset (ℂ × ℂ)} (h : H.card*C ≤ K*P.card^2) :
      q*H.card ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < K by rw [hk];positivity)
    rw [←mul_assoc,mul_comm K q,←hc',mul_comm C]
    exact h
  apply budget hu
  · rw [hk];exact rich_charge hq hb hb'
  · exact fee hs (border_charge hc hs hn' hd
      (fun _ h => hh _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)) h₁
  · exact fee hs (failure_charge hc hs hn hd
      (fun _ h => hh _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)) h₂
  · exact h₃ (heavy_charge hc hs (fun _ h => hh _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2))
  · exact h₃ (reverse_charge hc hs (fun _ h => hh _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2))
  exact hgrid G (fun _ h => (mem_filter.mp h).2)

end Directions.BandGap.Lift.Angles
