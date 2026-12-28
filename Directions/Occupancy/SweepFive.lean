module

public import Directions.Occupancy.SweepCells

/-!
# A weighted count using five distinct columns
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {α : Type*} {E F : Finset α} {w : α → ℕ} {e f : α}
    {n k b i j t u m : ℕ}

variable {T U : α → Finset ℕ} {A : Finset ℕ} {d r : α → ℕ}

/-- Any five active observations of event e occur jointly in at most r e events. -/
def Five (E : Finset α) (T : α → Finset ℕ) (r : α → ℕ) : Prop :=
  ∀ e ∈ E, ∀ X ⊆ T e, X.card = 5 → (E.filter fun f => X ⊆ T f).card ≤ r e

theorem Five.mono (a : Five E T r) (hF : F ⊆ E) (hs : ∀ e ∈ F, U e ⊆ T e) :
    Five F U r := by
  intro e he X hx h
  apply le_trans _ (a e (hF he) X (hx.trans (hs e he)) h)
  apply card_le_card
  intro f hf
  obtain ⟨hf,ht⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hF hf,ht.trans (hs f hf)⟩

theorem Five.weight (a : Five E T r) (hw : ∀ e ∈ E, w e * r e = m)
    (hX : A.card = 5) : ∑ e ∈ E with A ⊆ T e, w e ≤ m := by
  let F := E.filter fun e => A ⊆ T e
  rcases F.eq_empty_or_nonempty with h|h
  · change ∑ e ∈ F, w e ≤ m
    simp [h]
  obtain ⟨e,he,hm⟩ := F.exists_max_image w h
  obtain ⟨he,ht⟩ := mem_filter.mp he
  apply (sum_le_card_nsmul _ _ _ hm).trans
  rw [smul_eq_mul,mul_comm,←hw e he]
  exact Nat.mul_le_mul_left _ (a e he _ ht hX)

theorem Five.count (a : Five E T r) (hw : ∀ e ∈ E, w e * r e = m)
    (hA : ∀ e ∈ E, T e ⊆ A) :
    ∑ e ∈ E, w e * (T e).card.choose 5 ≤ m*A.card.choose 5 := by
  have h (e) (he : e ∈ E) :
      w e * (T e).card.choose 5 = ∑ X ∈ powersetCard 5 A, if X ⊆ T e then w e else 0 := by
    rw [←sum_filter,show (powersetCard 5 A).filter (fun X => X ⊆ T e) =
        powersetCard 5 (T e) by
      ext X
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (hA e he),h.2⟩,h.1⟩⟩,
      sum_const,card_powersetCard,smul_eq_mul,mul_comm]
  rw [sum_congr rfl h,sum_comm,mul_comm m,←card_powersetCard,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro X hX
  rw [←sum_filter]
  exact a.weight hw (mem_powersetCard.mp hX).2

theorem small_five (hn : 8 ≤ n) : n^5 ≤ 32*(120*n.choose 5) := by
  have h := Nat.pow_sub_le_descFactorial n 5
  rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 5 = 120 by decide] at h
  have he := Nat.pow_le_pow_left (show n ≤ 2*(n+1-5) by omega) 5
  rw [mul_pow] at he
  exact he.trans (Nat.mul_le_mul_left _ h)


theorem pointwise {D W J B R N : ℕ} (hp : 0 < W) (hw : B*J = m)
    (h₁ : D ≤ W) (h₂ : D^5*J ≤ W^4) :
    m*N^4*R*(D*n) ≤ m*(8*N^4*R+N^5)*W + 32*R^5*120*(B*n.choose 5) := by
  by_cases hn : 8 ≤ n
  · by_cases hn' : D*n*R ≤ W*N
    · apply le_trans _ (Nat.le_add_right ..)
      linarith only [Nat.mul_le_mul_left (m*N^4) hn',Nat.zero_le (m*N^4*R*W)]
    apply le_trans _ (Nat.le_add_left ..)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 4)
    have h₃ : m*D^5 ≤ B*W^4 := by
      rw [←hw,mul_assoc,mul_comm J]
      exact Nat.mul_le_mul_left _ h₂
    calc
      _ = (W*N)^4*(m*R*(D*n)) := by ring
      _ ≤ (D*n*R)^4*(m*R*(D*n)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = R^5*(m*D^5*n^5) := by ring
      _ ≤ R^5*(B*W^4*(32*(120*n.choose 5))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h₃ (small_five hn))
      _ = _ := by ring
  apply le_trans _ (Nat.le_add_right ..)
  have he := Nat.mul_le_mul h₁ (show n ≤ 8 by omega)
  linarith only [Nat.mul_le_mul_left (m*N^4*R) he,Nat.zero_le (m*N^5*W)]

theorem Five.local_bound {R : ℕ} (a : Five E T r) (hA : ∀ e ∈ E, T e ⊆ A)
    (hw : ∀ e ∈ E, 0 < w e) (hr : ∀ e ∈ E, 0 < r e)
    (hd : ∀ e ∈ E, d e ≤ w e) (hd' : ∀ e ∈ E, (d e)^5*r e ≤ (w e)^4)
    (hk : 0 < R) (hb : ∑ e ∈ E, w e ≤ 5*R^5) :
    (∑ e ∈ E, d e * (T e).card) ≤ 37*A.card*R^4+40*R^5 := by
  by_cases h : A.card = 0
  · have hz : (∑ e ∈ E, d e * (T e).card) = 0 := sum_eq_zero fun e he =>
      by rw [show (T e).card = 0 by have := card_le_card (hA e he);omega,mul_zero]
    rw [hz]
    omega
  let M := ∏ e ∈ E, r e
  let B := fun e => M/r e
  have hp : 0 < M := prod_pos hr
  have he (e) (he : e ∈ E) : B e*r e = M := Nat.div_mul_cancel (dvd_prod_of_mem _ he)
  have hc := a.count he hA
  have hu := Nat.descFactorial_le_pow A.card 5
  rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 5 = 120 by decide] at hu
  have hv := Nat.mul_le_mul_left M hu
  have ht : 0 < A.card := Nat.pos_of_ne_zero h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < M*A.card^4*R)
  rw [mul_sum]
  apply (sum_le_sum (s := E) (fun e he' =>
    pointwise (n := (T e).card) (N := A.card) (R := R) (hw e he') (he e he')
      (hd e he') (hd' e he'))).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  linarith only [Nat.mul_le_mul_left (M*(8*A.card^4*R+A.card^5)) hb,
    Nat.mul_le_mul_left (32*R^5*120) hc,Nat.mul_le_mul_left (32*R^5) hv]

end Sweep

end Directions
