/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleLocal

/-!
# Summing the estimates over the grid of angular and rank intervals
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

open Sift Escape28.Clock LineBound

def Regular (P : Finset ℂ) (S K C L R : ℕ) (e : ℂ × ℂ) :=
  e ∈ witnesses P L R ∧ Short P K e ∧ ¬border S L (tick P e.1 e.2) ∧
  ¬failure P S (tick P e.1 e.2/S) e.1 ∧ ¬Heavy P S C e ∧ ¬Heavy P S C e.swap

theorem Regular.frame (hc : Rank.Projection.Clean P) (hs : 0 < S) (hr : S*S ≤ R)
    (h : Regular P S K C L R e) (hk : key P S e = (k,b)) :
    e ∈ goodFrames P (tickets S (fun i => nearby P L (i+S*k))) (pick P S k) := by
  obtain ⟨hw,he,hb,hp,_⟩ := h
  have ht : tick P e.1 e.2/S = k := (Prod.mk.inj hk).1
  rw [ht] at hp
  obtain ⟨z,hz,hg⟩ := good_column hc hs hr hw ht hb hp
  have hi := Nat.mod_add_div (tick P e.1 e.2) S
  rw [ht] at hi
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hz.1.left,hz.1.right⟩,z,hz,
    mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.mod_lt (tick P e.1 e.2) hs),?_⟩⟩
  simp only [hi]
  exact hg

theorem grid (q C L : ℕ) :
    ∃ M : ℕ, ∀ {P : Finset ℂ} {S K B D R : ℕ} {E : Finset (ℂ × ℂ)},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      q*(B+1)^M < S → S ≤ P.card → S*S ≤ R →
      (∀ e ∈ E, Regular P S K C L R e) → q*E.card ≤ 2*(D+1)*P.card^2 := by
  obtain ⟨M,h⟩ := ambient_tickets q (2*L+1) (4*C+1)
  refine ⟨M,?_⟩
  intro P S K B D R E hc hp hd ht hn hr he
  have hs : 0 < S := by omega
  let Z := bins (lines P).card S ×ˢ bins P.card S
  have hz : (E.filter fun e => key P S e ∈ Z) = E := by
    apply filter_true_of_mem
    intro e hh
    exact key_mem hc (he _ hh).2.1 _
  calc
    q*E.card = q*∑ a ∈ Z, (E.filter fun e => key P S e = a).card := by
      rw [sum_card_fiberwise_eq_card_filter,hz]
    _ ≤ ∑ _a ∈ Z, S^2 := by
      rw [mul_sum]
      apply sum_le_sum
      rintro ⟨k,b⟩ _
      apply le_of_lt
      apply h (G:=fun i => nearby P L (i+S*k)) (f:=pick P S k)
        (hp.mono (filter_subset ..)) ht (box_size hc S C k b) (fun i _ => nearby_size ..)
      · intro e hh
        obtain ⟨hh,hk⟩ := mem_filter.mp hh
        obtain ⟨_,hf,_,_,h₁,h₂⟩ := he e hh
        exact boxed hc hs hf.1 hk h₁ h₂
      intro e hh
      obtain ⟨hh,hk⟩ := mem_filter.mp hh
      exact (he e hh).frame hc hs hr hk
    _ = ((bins (lines P).card S).card*S)*((bins P.card S).card*S) := by
      unfold Z
      rw [sum_const,smul_eq_mul,card_product]
      ring
    _ ≤ ((D+1)*P.card)*((1+1)*P.card) :=
      Nat.mul_le_mul (bins_size hd hn) (bins_size (by rw [one_mul]) hn)
    _ = _ := by ring

end Directions.BandGap.Lift.Angles
