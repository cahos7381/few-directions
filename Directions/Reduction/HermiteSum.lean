module

public import Directions.Reduction.HermiteAlong

/-!
# The three scalar balances on each direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hermite

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A : Finset ℂ} {x y z p q a b : ℂ} {t u d h r : ℝ}
  {n m k i j : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]} {Q R : ℝ[X][X]}

theorem cancel (hp : Regular P) (ht : t ∈ slopeSet P) {W : ℂ → ℝ}
    (hc : ∀ x ∈ P, ∀ y ∈ P, level t x = level t y → W x = W y) :
    ∑ x ∈ P, (Jet.weight P x).eval t * W x = 0 := by
  let i := Grid.rank (slopeSet P) t
  have aux (x : ℂ) (hx : x ∈ P) (he : ¬active P i x) : (Jet.weight P x).eval t=0 := by
    rw [weight_root hp hx,Jet.holes]
    refine mem_sdiff.mpr ⟨ht,?_⟩
    intro h
    obtain ⟨y,hy,hh⟩ := mem_image.mp h
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact he ⟨y,hx,hy,hne.symm,by rw [tick,hh]⟩
  apply sum_involution (fun x _ => Wiring.next P i x)
  · intro x hx
    by_cases h : active P i x
    · have hy := h.next
      have he := Grid.rank_inj _ hy.mem ht hy.at_tick
      have ht' := (collision (hp.re_ne hx hy.snd hy.ne)).mpr he
      rw [hc x hx _ hy.snd ht',opposite hp hx hy.snd hy.ne he,neg_mul,neg_add_cancel]
    rw [Wiring.next,dite_eq_right h,aux _ hx h,zero_mul,add_zero]
  · intro x hx hn
    have h : active P i x := by_contra fun he => hn (by rw [aux _ hx he,zero_mul])
    exact h.next.ne.symm
  · exact fun _ hx => next_mem hx _
  · exact fun x _ => hp.reverse i x

theorem cube (hp : Regular P) (hs : 2*(lines P).card+3 < 3*P.card) (t : ℝ) :
    ∑ x ∈ P, (Jet.weight P x).eval t ^ 2 * (derivative (Jet.weight P x)).eval t = 0 := by
  have h := Jet.count hp (by omega)
  rw [← Turn.slope_count hp] at hs
  have hz := Jet.odd_identity (r:=0) hp (by decide : Odd 3) (by omega)
  have he := congrArg (fun F : ℝ[X] => (derivative F).eval t) hz
  simp only [moment,pow_zero,one_mul,map_sum,derivative_pow,eval_finsetSum,eval_mul,eval_C,
    eval_pow,map_zero,eval_zero] at he
  norm_num at he
  simp_rw [mul_assoc] at he
  rw [← mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem x_cancel (hp : Regular P) (hq : Table P Q)
    (hs : 2*(lines P).card+3 < 3*P.card) (ht : t ∈ slopeSet P) :
    ∑ x ∈ P, x.re * ((Jet.weight P x).eval t * (prime Q x).eval t) = 0 := by
  have h := cancel (W:=fun x => (along Q x).eval t) hp ht
    (fun _ _ _ _ h => along_node h Q)
  have hg := cube hp hs t
  calc
    _ = 2*(∑ x ∈ P, (Jet.weight P x).eval t ^ 2 * (derivative (Jet.weight P x)).eval t) -
         ∑ x ∈ P, (Jet.weight P x).eval t * (along Q x).eval t := by
          rw [mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun x hx => by rw [along_table hq hx];ring
    _ = 0 := by rw [hg,h];ring

end Hermite

end Directions
