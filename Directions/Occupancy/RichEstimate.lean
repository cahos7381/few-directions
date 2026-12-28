module

public import Directions.Occupancy.RichHolder

/-!
# An explicit interface for the unweighted incidence estimate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich

/-- Bounds for the number of distinct rich traces. Only the range T ≤ 100√|O|
    is used. The two alternatives allow a main incidence term and a
    Szemerédi–Trotter term. -/
def Estimate (s α β c : ℕ) : Prop :=
  ∀ (O : Finset ℂ) (U : Finset (Finset ℂ)) (T : ℕ), Set.InjOn re ↑O →
    c ≤ T → T^2 ≤ 10000*O.card →
    (∀ X ∈ U, trace O X ∧ T ≤ 2*X.card) →
    T^s*U.card^α ≤ c^s*O.card^β ∨ T^3*U.card ≤ c^3*O.card^2

/-- All scale conditions are integer inequalities. -/
structure Scale (s α β c n q r H J : ℕ) : Prop where
  exp : 8*α ≤ s
  pow : 0 < α
  min : 10 ≤ c
  large : c ≤ J
  high : q^2 ≤ 10000*n
  cap : H^2 ≤ r
  pos : 0 < H
  main : c^s*n^β ≤ J^s*r^(2*α)
  rest : c^3*n^2*q^2 ≤ J^5*r^2

theorem absorption (ho : 0<α) (he : 8*α ≤ s) (hj : 0 < J) (ht : J≤T)
    (hb : T^s*N^α ≤ J^s*r^(2*α)) : T^8*N ≤ J^8*r^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_of_pow_le_pow_left₀ ho.ne' (by omega : 0 ≤ J^8*r^2)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hj d)
  calc
    _ ≤ T^d*(T^8*N)^α := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
    _ = T^(8*α+d)*N^α := by rw [pow_add,pow_mul,mul_pow];ring
    _ ≤ J^(8*α+d)*r^(2*α) := hb
    _ = _ := by rw [pow_add,pow_mul,pow_mul,mul_pow];ring

theorem main_rate (hk : 0<k) (hj : 0<J) (hY : x^5 ≤ 2*40000^4*r^8*N)
    (hn : (k^5*J)^8*N ≤ J^8*r^2) :
    k*(k^5*J*x) ≤ 10000*J*r^2 := by
  have hv : k^40 * N ≤ r^2 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hj 8)
    convert hn using 1
    ring
  have hw : k^30*N ≤ r^2 := le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by decide))) hv
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by omega)
  calc
    _ = k^30*J^5*x^5 := by ring
    _ ≤ k^30*J^5*(2*40000^4*r^8*N) := Nat.mul_le_mul_left _ hY
    _ = (2*40000^4)*(k^30*N)*J^5*r^8 := by ring
    _ ≤ (10000^5)*r^2*J^5*r^8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) hw))
    _ = _ := by ring


theorem other_rate (hk : k≤V) (hu : V^5*J ≤ 32*q)
    (hY : x^5 ≤ 2*40000^4*r^8*N) (hn : (k^5*J)^3*N ≤ c^3*n^2)
    (hr : c^3*n^2*q^2 ≤ J^5*r^2) :
    V*(k^5*J*x) ≤ 4*k*(10000*J*r^2) := by
  have he : V^5*(k^5*J)^2 ≤ k^5*(32*q)^2 := by
    calc
      _ = V^5*k^5*k^5*J^2 := by ring
      _ ≤ V^5*k^5*V^5*J^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 5))
      _ = k^5*(V^5*J)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by omega)
  calc
    _ = V^5*(k^5*J)^5*x^5 := by ring
    _ ≤ V^5*(k^5*J)^5*(2*40000^4*r^8*N) := Nat.mul_le_mul_left _ hY
    _ = (2*40000^4)*r^8*((V^5*(k^5*J)^2)*((k^5*J)^3*N)) := by ring
    _ ≤ 10000^5*r^8*(k^5*(32*q)^2*(c^3*n^2)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.mul_le_mul he hn)
    _ = 10000^5*r^8*(k^5*32^2)*(c^3*n^2*q^2) := by ring
    _ ≤ 10000^5*r^8*(k^5*32^2)*(J^5*r^2) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

theorem endpoint (q : ℕ) (hj : 0<J) :
    ∃ V : ℕ, 0<V ∧ q < V^5*J ∧ (J ≤ q → V^5*J ≤ 32*q) := by
  have hu : ∃ v : ℕ, q<v^5*J := by
    refine ⟨q+1,lt_of_lt_of_le (Nat.lt_succ_self _) ?_⟩
    exact le_trans (Nat.le_self_pow (by decide : 5 ≠ 0) _) (Nat.le_mul_of_pos_right _ hj)
  let V := Nat.find hu
  have hv : q<V^5*J := Nat.find_spec hu
  have hp : 0<V := by by_contra! h;rw [show V=0 by omega] at hv;simp at hv
  refine ⟨V,hp,hv,?_⟩
  intro hl
  have hg : 1<V := by by_contra! h;rw [show V=1 by omega,one_pow,one_mul] at hv;omega
  have hn : (V-1)^5*J ≤ q := not_lt.mp (Nat.find_min hu (by change V-1<V;omega))
  calc
    _ ≤ (2*(V-1))^5*J := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 32*((V-1)^5*J) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hn

end Rich

end Views

end Directions
