module

public import Addenda.Asymptotics.Anti28Fiber

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open Polynomial
namespace Fiber

variable {r d j : ℕ} {P B : V → Polynomial ℝ} {a : ℝ}

structure Divisor (B : V → Polynomial ℝ) (d : ℕ) (a : ℝ) : Prop where
  fiber : Fiber d B
  top : ∀ y, (B y).coeff d = a
  pos : 0 < d
  ne : a ≠ 0

theorem Divisor.degree (h : Divisor B d a) (y : V) : (B y).natDegree = d :=
  natDegree_eq_of_le_of_coeff_ne_zero (h.fiber.deg y) (by rw [h.top]; exact h.ne)

theorem Divisor.drop (hB : Divisor B d a) (hp : Fiber r P)
    (hj : d ≤ j+1) (hj' : j+1 ≤ r) (hmax : ∀ y, (P y).natDegree ≤ j+1) :
    ∃ Q, Fiber r Q ∧ (∀ y, (Q y).natDegree ≤ j) ∧ (∀ y, B y ∣ P y - Q y) := by
  let k := j+1-d
  have hk : k+d=j+1 := by unfold k; omega
  let W := fun y => C (a⁻¹ * (P y).coeff (j+1)) * X^k
  have hw := ((const ((hp.coeff (j+1)).smul a⁻¹)).mul (pow k)).mul hB.fiber
  rw [show r-(j+1)+k+d=r by omega] at hw
  refine ⟨_,hp.sub hw,?_,?_⟩
  · intro y
    change (P y - W y*B y).natDegree ≤ j
    have hW : (W y).natDegree ≤ k := by
      simpa only [W,natDegree_C,natDegree_X_pow,zero_add] using
        (natDegree_mul_le (p:=C (a⁻¹ * (P y).coeff (j+1))) (q:=X^k))
    have hh : (W y*B y).natDegree ≤ j+1 :=
      natDegree_mul_le.trans ((Nat.add_le_add hW (hB.fiber.deg y)).trans_eq hk)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub]
    by_cases hn' : n=j+1
    · have hu := high hW (hB.fiber.deg y)
      rw [hk,hB.top] at hu
      rw [hn',hu]
      simp only [W,coeff_C_mul,coeff_X_pow,ite_true,mul_one]
      rw [mul_right_comm,inv_mul_cancel₀ hB.ne,one_mul,sub_self]
    rw [natDegree_le_iff_coeff_eq_zero.mp (hmax y) n (by omega),
      natDegree_le_iff_coeff_eq_zero.mp hh n (by omega),sub_zero]
  intro y
  change B y ∣ P y - (P y - W y * B y)
  rw [sub_sub_cancel]
  exact dvd_mul_left _ _

theorem Divisor.reduce_aux (hB : Divisor B d a) (hj : j ≤ r) (hp : Fiber r P)
    (hmax : ∀ y, (P y).natDegree ≤ j) :
    ∃ Q, Fiber r Q ∧ (∀ y, (Q y).natDegree < d) ∧ (∀ y, B y ∣ P y - Q y) := by
  induction j generalizing P with
  | zero => exact ⟨P,hp,fun y => (hmax y).trans_lt hB.pos,fun y => by simp⟩
  | succ j ih =>
    by_cases he : d ≤ j+1
    · obtain ⟨R,hR,hr,hd⟩ := hB.drop hp he hj hmax
      obtain ⟨Q,hQ,hq,ht⟩ := ih (by omega) hR hr
      refine ⟨Q,hQ,hq,?_⟩
      intro y
      simpa only [sub_add_sub_cancel] using dvd_add (hd y) (ht y)
    exact ⟨P,hp,fun y => (hmax y).trans_lt (lt_of_not_ge he),fun y => by simp⟩

theorem Divisor.reduce (hB : Divisor B d a) (hp : Fiber r P) :
    ∃ Q, Fiber r Q ∧ (∀ y, (Q y).natDegree < d) ∧ (∀ y, B y ∣ P y - Q y) :=
  hB.reduce_aux (le_refl r) hp hp.deg

theorem Divisor.unique (hB : Divisor B d a) (y : V)
    {F G : Polynomial ℝ} (hf : F.natDegree < d) (hg : G.natDegree < d)
    (h : B y ∣ F-G) : F = G := by
  by_contra hn
  have he := natDegree_le_of_dvd h (sub_ne_zero.mpr hn)
  rw [hB.degree] at he
  exact (lt_irrefl d) (he.trans_lt (natDegree_sub_le .. |>.trans_lt (max_lt hf hg)))

end Fiber
end Directions.Anti

