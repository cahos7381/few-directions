module

public import Addenda.Configurations.OrderStep

/-!
# Separating equal frequencies from finitely many moments
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

private theorem erase_drop {ι : Type*} [DecidableEq ι] {S : Finset ι} {j : ι} (f : ι → ℂ)
    (hj : j ∈ S) (hz : f j = 0) : ∑ i ∈ S.erase j, f i = ∑ i ∈ S, f i := by
  simpa only [hz,add_zero] using sum_erase_add S f hj

/-- Equal frequencies are allowed. The sum of their weights vanishes,
even though the individual weights need not vanish. -/
theorem collect {ι : Type*} (S : Finset ι) (a b : ι → ℂ) (w : ℂ)
    (hm : ∀ t : ℕ, t < S.card → ∑ i ∈ S, b i * (a i)^t = 0) :
    ∑ i ∈ S, (if a i = w then b i else 0) = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases hc : ∀ i ∈ S, a i = w
    · by_cases he : S = ∅
      · simp [he]
      have h := hm 0 (card_pos.mpr (ne_empty_iff_nonempty.mp he))
      exact Eq.trans (sum_congr rfl fun i hi => by simp [hc i hi]) h
    push Not at hc
    obtain ⟨j,hj,hne⟩ := hc
    let c := fun i => b i * (a i - a j)
    have hstep (t) (ht : t < (S.erase j).card) :
        ∑ i ∈ S.erase j, c i * (a i)^t = 0 := by
      have ht' : t+1 < S.card := by rw [card_erase_of_mem hj] at ht;omega
      rw [erase_drop (fun i => c i * (a i)^t) hj (by simp [c])]
      calc
        _ = (∑ i ∈ S, b i*(a i)^(t+1)) - (∑ i ∈ S, b i*(a i)^t)*a j := by
          rw [sum_mul,←sum_sub_distrib]
          exact sum_congr rfl fun i _ => by dsimp [c];rw [pow_succ];ring
        _ = 0 := by rw [hm _ ht',hm _ (by omega),zero_mul,sub_zero]
    have hh := ih _ (erase_ssubset hj) c hstep
    apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hne))
    rw [zero_mul,sum_mul]
    rw [erase_drop (fun i => if a i = w then c i else 0) hj (by simp [hne])] at hh
    refine Eq.trans (sum_congr rfl ?_) hh
    intro i _
    by_cases he : a i = w <;> simp [he,c]


def pair (x y : ℂ) (t : ℕ) : ℂ := y * x^t - conj y * (conj x)^t

def weight (w x y : ℂ) : ℂ :=
  (if x = w then y else 0) - (if conj x = w then conj y else 0)

def Balanced (x y z p q u : ℂ) : Prop :=
  ∀ w, weight w x p + weight w y q + weight w z u = 0

theorem balance (hm : ∀ t : ℕ, t < 6 →
    pair x p t + pair y q t + pair z u t = 0) : Balanced x y z p q u := by
  let a : Fin 6 → ℂ := ![x,conj x,y,conj y,z,conj z]
  let b : Fin 6 → ℂ := ![p,-conj p,q,-conj q,u,-conj u]
  intro w
  have h := collect univ a b w (by
    intro t ht
    have h := hm t (by simpa using ht)
    unfold pair at h
    rw [Fin.sum_univ_six]
    change p*x^t + (-conj p)*(conj x)^t + q*y^t + (-conj q)*(conj y)^t +
      u*z^t + (-conj u)*(conj z)^t = 0
    linear_combination h)
  rw [Fin.sum_univ_six] at h
  change (if x = w then p else 0) + (if conj x = w then -conj p else 0) +
    (if y = w then q else 0) + (if conj y = w then -conj q else 0) +
    (if z = w then u else 0) + (if conj z = w then -conj u else 0) = 0 at h
  have neg (b : Prop) [Decidable b] (c : ℂ) :
      (if b then -c else 0) = -(if b then c else 0) := by split <;> simp
  simp only [neg] at h
  unfold weight
  linear_combination h

theorem Balanced.link (h : Balanced x y z p q u) (hx : conj x ≠ x) (hp : p ≠ 0)
    (hpu : ‖p‖ ≠ ‖u‖) : y = x ∨ conj y = x := by
  by_contra! hne
  have he := h x
  simp only [weight,ite_true,hx,ite_false,hne.1,hne.2,sub_zero,add_zero] at he
  by_cases hz : z = x
  · have hne : conj z ≠ x := hz.symm ▸ hx
    rw [ite_eq_left hz,ite_eq_right hne,sub_zero,add_eq_zero_iff_eq_neg] at he
    exact hpu (by rw [he,norm_neg])
  simp only [hz,ite_false] at he
  by_cases hv : conj z = x
  · rw [ite_eq_left hv,zero_sub,←sub_eq_add_neg,sub_eq_zero] at he
    exact hpu (by rw [he,norm_conj])
  simp only [hv,ite_false,sub_zero,add_zero] at he
  exact hp he

theorem Balanced.flip (h : Balanced x y z p q u) : Balanced y x z q p u := by
  intro w
  rw [add_comm (weight w y q)]
  exact h w

theorem Balanced.perm (h : Balanced x y z p q u) : Balanced x z y p u q := by
  intro w
  rw [add_right_comm]
  exact h w

end Conductor

end Directions
