module

public import Addenda.Limits.LoomBuckets

/-!
Finite supersaturation of triangles at all aligned scales.
The target subset is allowed to depend on the block and on the observer.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P : Finset ℂ} {D n L q b k a i j K M r : ℕ} {x y z u v : ℂ}
    {e : ℂ × ℂ} {A : ℕ → ℂ → Finset ℂ}

def IncidentCost (P : Finset ℂ) (K q L : ℕ) :=
  ∀ T : ℕ → Finset ℂ, q*(incident P K T).card <
    P.card^2 + q*(internal P K T).card*L

theorem global_load (hp : Regular P) (hk : 0 < K) (hm : (lines P).card ≤ a*K)
    (h : Substars P K A) (hc : IncidentCost P K q L) :
    q*loadStars P K a A ≤ 16*K*P.card^2 + 2*q*L*seams P K a A := by
  have hu (r) (_ : r ∈ range (8*K)) :
      q*vertexMass P K a (bucket P K A r) ≤
      2*P.card^2 + 2*q*L*(internal P K (bucket P K A r)).card := by
    have h₁ := vertexMass_bound (K:=K) (a:=a) hp (h.bucket_sub r)
    have h₂ := hc (bucket P K A r)
    linarith only [Nat.mul_le_mul_left q h₁,h₂]
  have h₃ := sum_le_sum hu
  rw [← mul_sum,← h.load_eq hp hk a,sum_add_distrib,
    sum_const_nat (m:=2*P.card^2) (fun _ _ => rfl),card_range,← mul_sum] at h₃
  linarith only [h₃,Nat.mul_le_mul_left (2*q*L) (h.seams_bound hp hk hm)]

theorem triangles_bound (hp : Regular P) (hk : 0 < K) (hm : (lines P).card ≤ a*K)
    (ha : a*K ≤ (D+1)*P.card) (h : Substars P K A) (hc : IncidentCost P K q L) :
    q*K*(selections P a A)^2 ≤
      (D+1)*P.card^2*(16*K*P.card^2 + 2*q*L*seams P K a A) := by
  calc
    _ ≤ q*K*(a*P.card*loadStars P K a A) := Nat.mul_le_mul_left _ (stars_cauchy h a)
    _ = a*K*P.card*(q*loadStars P K a A) := by ring
    _ ≤ (D+1)*P.card*P.card*(16*K*P.card^2 + 2*q*L*seams P K a A) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) (global_load hp hk hm h hc)
    _ = _ := by ring

theorem triangles_positive (hp : Regular P) (hk : 0 < K) (hm : (lines P).card ≤ a*K)
    (ha : a*K ≤ (D+1)*P.card) (h : Substars P K A)
    (hc : IncidentCost P K (32*(D+1)*r^2) L)
    (he : P.card^2 ≤ r*selections P a A) :
    K*P.card^2 ≤ 4*(D+1)*r^2*L*seams P K a A := by
  by_cases hn : P.card=0
  · simp [hn]
  have h₁ := triangles_bound hp hk hm ha h hc
  have h₂ := Nat.mul_le_mul_left (32*(D+1)*K) (Nat.pow_le_pow_left he 2)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*(D+1)*P.card^2 by positivity)
  linarith only [h₁,h₂]

def periods (n D K : ℕ) := D*n/K+1

theorem period_range (hk : 0 < K) (hn : K ≤ n) (D : ℕ) :
    D*n ≤ periods n D K*K ∧ periods n D K*K ≤ (D+1)*n := by
  refine ⟨((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)).le,?_⟩
  unfold periods
  rw [Nat.add_mul,one_mul]
  exact (Nat.add_le_add (Nat.div_mul_le_self _ _) hn).trans_eq (by ring)

theorem star_density (hd : 2 ≤ D) (hr : 0 < r) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M : ℕ, 0 < M → L*M ≤ P.card → ∀ A, Substars P (L*M) A →
      P.card^2 ≤ r*selections P (periods P.card D (L*M)) A →
      L*M*P.card^2 ≤ 4*(D+1)*r^2*L*seams P (L*M) (periods P.card D (L*M)) A := by
  obtain ⟨L,N,hl,hu⟩ := incident_bound hd (show 0 < 32*(D+1)*r^2 by positivity)
  refine ⟨L,N,hl,?_⟩
  intro P hp hn hm hnc M hM hsize A h he
  obtain ⟨h₁,h₂⟩ := period_range (Nat.mul_pos hl hM) hsize D
  exact triangles_positive hp (Nat.mul_pos hl hM) (hm.trans h₁) h₂ h
    (hu P hp hn hm hnc M) he


end Directions.Wiring.Sectors
