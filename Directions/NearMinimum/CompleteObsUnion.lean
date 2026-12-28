module

public import Directions.NearMinimum.CompleteObsLoss

/-!
# Counting the union of columns and one internal row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
theorem count_union {a t r : ℕ} {I : Finset ℂ} (U : Finset Color) (F : ℂ → Finset Color)
    (ha : ∀ p ∈ I, a ≤ (F p).card+t)
    (ht : ∀ p ∈ I, (F p ∩ U).card ≤ t)
    (hr : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → (F p ∩ F q).card ≤ r) :
    2*(U.card + I.card*a) ≤ 2*(U ∪ I.biUnion F).card + 4*I.card*t + I.card*I.card*r := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p I hp ih =>
    have hi := subset_insert p I
    have h₁ := ih (fun _ h => ha _ (hi h)) (fun _ h => ht _ (hi h))
      (fun _ h _ h' => hr _ (hi h) _ (hi h'))
    have h₂ : (F p ∩ I.biUnion F).card ≤ I.card*r := by
      have hsub : F p ∩ I.biUnion F ⊆ I.biUnion (fun q => F p ∩ F q) := by
        intro x hx
        obtain ⟨hx,hx'⟩ := mem_inter.mp hx
        obtain ⟨q,hq,hx'⟩ := mem_biUnion.mp hx'
        exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hx,hx'⟩⟩
      exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ (fun q hq =>
        hr p (mem_insert_self ..) q (hi hq) (fun he => hp (he.symm ▸ hq))))
    have h₃ : (F p ∩ (U ∪ I.biUnion F)).card ≤ t + I.card*r := by
      rw [inter_union_distrib_left]
      exact (card_union_le ..).trans (Nat.add_le_add (ht _ (mem_insert_self ..)) h₂)
    have h₄ := card_union_add_card_inter (F p) (U ∪ I.biUnion F)
    rw [biUnion_insert,union_left_comm,card_insert_of_notMem hp]
    linarith only [h₁,h₃,h₄,ha p (mem_insert_self ..),Nat.zero_le r]


def target (Q D : ℕ) := Q*D+1
def accuracy (Q D : ℕ) := 5*Q*target Q D^2

theorem budget (ht : t ≤ target Q D) (n : ℕ) :
    Q*(4*t*(n/accuracy Q D)+t*t*(n/accuracy Q D)) ≤ n := by
  have hp : 0<target Q D := Nat.succ_pos _
  have h₁ : t*t ≤ target Q D^2 := by rw [sq];exact Nat.mul_le_mul ht ht
  have h₂ := ht.trans ((Nat.le_mul_of_pos_right _ hp).trans_eq (sq _).symm)
  have h₃ : 4*t + t*t ≤ 5*target Q D^2 := by omega
  have he : Q*(4*t+t*t) ≤ accuracy Q D := (Nat.mul_le_mul_left _ h₃).trans_eq
    (by unfold accuracy;ring)
  rw [←add_mul,←mul_assoc]
  exact (Nat.mul_le_mul_right _ he).trans (Nat.mul_div_le ..)

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem count (hn : 6 ≤ P.card) (hd : 0<D)
    (hm : minimum Q D (accuracy Q D) ≤ P.card)
    (ht : t ≤ target Q D) (he : t ≤ (((P \ X).erase 0).image symmetry).card) :
    2*Q*(X.card + t*(contained I T X).card) ≤ 2*Q*D*P.card+P.card+6*Q := by
  let H := accuracy Q D
  have h₀ : 0<P.card := by omega
  have hq := Nat.pos_of_mul_pos_right (h₀.trans_le a₀.many)
  have hH : 0<H := by unfold H accuracy target;positivity
  obtain ⟨W,hw,hw',hc⟩ := representatives _ he
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (h₀.trans_le a₀.many))
  have hj : W ⊆ P \ X := hw.trans (erase_subset ..)
  let F := column (contained I T X) T
  let U := base X (T i)
  obtain ⟨h₁,h₂⟩ := a₀.separation hn hd hm
  have ha (p) (hp : p ∈ W) : (contained I T X).card ≤ (F p).card+P.card/H :=
    (a₀.column_size (hj hp)).symm.le.trans (Nat.le_add_right ..)
  have hb (p) (hp : p ∈ W) : (F p ∩ U).card ≤ P.card/H := by
    rw [Nat.le_div_iff_mul_le hH,mul_comm]
    exact (Nat.mul_le_mul_left _ (a₀.column_old hn (hj hp) hi)).trans (h₁ _ (hw hp))
  have hq' (p) (hp : p ∈ W) (q) (hq : q ∈ W) (hne : p ≠ q) :
      (F p ∩ F q).card ≤ P.card/H := by
    rw [Nat.le_div_iff_mul_le hH,mul_comm]
    exact (Nat.mul_le_mul_left _ (a₀.column_shared hn (hj hp) q)).trans
      (h₂ p (hw hp) q (hw hq) (fun h => hne (hw' hp hq h)))
  have hs : U ∪ W.biUnion F ⊆ colors P I T := by
    refine union_subset (a₀.base_sub (mem_filter.mp hi).1) ?_
    intro w ha
    obtain ⟨p,hp,hu⟩ := mem_biUnion.mp ha
    exact column_sub (hj hp) hu
  have hu := count_union U F ha hb hq'
  rw [hc] at hu
  have hx : X.card=U.card+3 := a₀.base_size hi
  rw [hx]
  unfold H at hu
  linarith only [Nat.mul_le_mul_left Q hu,budget ht P.card,
    Nat.mul_le_mul_left Q ((card_le_card hs).trans a₀.colors_le)]

end Stage

end CompleteViews

end Directions
