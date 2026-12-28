module

public import Directions.Conic.JetPair

/-!
# Odd powers cancel at every direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def moment (P : Finset ℂ) (k r : ℕ) :=
  ∑ x∈P,(track x)^r*(weight P x)^k

theorem moment_bound (hp : Regular P) (k r : ℕ) :
    (moment P k r).natDegree ≤ r+deficit P*k := by
  apply natDegree_sum_le_of_forall_le
  intro x hx
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow,weight_degree hp hx,mul_comm k]
  have h := Nat.mul_le_mul_left r (track_deg x)
  rw [mul_one] at h
  exact Nat.add_le_add_right h _

theorem odd_node (hp : Regular P) (ht : t∈slopeSet P) (hk : Odd k) (r : ℕ) :
    (moment P k r).eval t = 0 := by
  let i := Grid.rank (slopeSet P) t
  have aux (x : ℂ) (hx : x∈P) (he : ¬active P i x) : (weight P x).eval t=0 := by
    rw [weight_root hp hx,holes]
    refine mem_sdiff.mpr ⟨ht,?_⟩
    intro h
    obtain ⟨y,hy,hh⟩ := mem_image.mp h
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact he ⟨y,hx,hy,hne.symm,by rw [tick,hh]⟩
  have hs (x : ℂ) (hx : x∈P) (he : ¬active P i x) :
      (track x).eval t^r*(weight P x).eval t^k=0 := by
    rw [aux x hx he,zero_pow hk.pos.ne',mul_zero]
  simp only [moment,eval_finsetSum,eval_mul,eval_pow]
  apply sum_involution (fun x _ => Wiring.next P i x)
  · intro x hx
    by_cases h : active P i x
    · have hy := h.next
      have he := Grid.rank_inj _ hy.mem ht hy.at_tick
      have ht' := (collision (hp.re_ne hx hy.snd hy.ne)).mpr he
      rw [ht',opposite hp hx hy.snd hy.ne he,hk.neg_pow,mul_neg,neg_add_cancel]
    rw [Wiring.next,dite_eq_right h,hs x hx h,add_zero]
  · intro x hx hn
    have h : active P i x := by_contra fun he => hn (hs x hx he)
    exact h.next.ne.symm
  · exact fun _ hx => next_mem hx _
  · exact fun x _ => hp.reverse i x

theorem odd_identity (hp : Regular P) (hk : Odd k)
    (hr : r+deficit P*k < (slopeSet P).card) : moment P k r = 0 :=
  zero_test ((moment_bound hp k r).trans_lt hr) fun _ ht => odd_node hp ht hk r

end Jet

end Directions
