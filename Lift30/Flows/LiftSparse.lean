/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftGeometry

/-!
# A density form of the lifted incidence estimate
-/

@[expose] public section
noncomputable section
open Finset Complex Filter
open scoped Classical

namespace Directions.BandGap.Lift

def cost (m B : ℕ) : ℕ :=
  (m*B^2)^2 + 3*((8*m+1152*m^2)*B^4)

def cutoff (q m B : ℕ) : ℕ := 2*q*cost m B + 1

def threshold (q m B : ℕ) : ℕ :=
  let k := cutoff q m B
  4*q*B + 1 + LineBound.viewLimit B k (m*(B^2*(k*B)^3))

variable {m B q H k n d a : ℕ}

theorem absorb (hd : d ≤ m*n) (hh : k*H ≤ n)
    (ha : k*k*a ≤ k*((d*B^2)^2*n^2) + 3*k*((8*k*H*d + 1152*d^2)*(n^2*B^4))) :
    k*k*a ≤ k*cost m B*n^4 := by
  have hu : 8*k*H*d + 1152*d^2 ≤ 8*n*(m*n) + 1152*(m*n)^2 := by
    rw [mul_assoc 8]
    gcongr
  apply ha.trans
  calc
    _ ≤ k*((m*n*B^2)^2*n^2) + 3*k*((8*n*(m*n) + 1152*(m*n)^2)*(n^2*B^4)) := by
      gcongr
    _ = _ := by unfold cost; ring

theorem configuration_few {P D : Finset ℂ} {G : ℂ → Finset ℂ} {C : Coordinates}
    (hp : LineBound P B) (hg : ∀ t ∈ D, (G t).card ≤ B) (hd : D.card ≤ m*P.card)
    (hn : threshold q m B ≤ P.card) (hh : cutoff q m B * H ≤ P.card)
    {A : Finset Quad} (ha : ∀ w ∈ A, Configuration C P D G H w) :
    q*A.card < P.card^4 := by
  let k := cutoff q m B
  have hk : 0 < k := Nat.succ_pos _
  unfold threshold at hn
  have hn' : LineBound.viewLimit B k (m*(B^2*(k*B)^3)) ≤ P.card := by
    exact (Nat.le_add_left ..).trans hn
  have hl : 4*q*B < P.card := (Nat.le_add_right (4*q*B+1) _).trans hn
  have hp' : 0 < P.card := by omega
  have h := absorb hd hh (configuration_bound hp hg hd hn' hk ha)
  rw [mul_assoc k k, mul_assoc k (cost m B)] at h
  have h' := Nat.le_of_mul_le_mul_left h hk
  have hu : 2*q*(A.filter Nonflat).card < P.card^4 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    calc
      k*(2*q*(A.filter Nonflat).card) = 2*q*(k*(A.filter Nonflat).card) := by ring
      _ ≤ 2*q*(cost m B*P.card^4) := Nat.mul_le_mul_left _ h'
      _ = 2*q*cost m B*P.card^4 := by ring
      _ < k*P.card^4 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hp' _)
  have hv : 2*q*(A.filter fun w => ¬Nonflat w).card < P.card^4 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left (2*q) (configuration_flat hp ha)) ?_
    linarith only [Nat.mul_lt_mul_of_pos_right hl (pow_pos hp' 3)]
  rw [← card_filter_add_card_filter_not (s:=A) Nonflat]
  linarith only [hu,hv]

theorem sparse {ι : Type*} {f : Filter ι} {P D : ι → Finset ℂ} {G : ι → ℂ → Finset ℂ}
    {C : ι → Coordinates} {H : ι → ℕ} {A : ι → Finset Quad}
    (hp : ∀ᶠ i in f, LineBound (P i) B) (hg : ∀ᶠ i in f, ∀ t ∈ D i, (G i t).card ≤ B)
    (hd : ∀ᶠ i in f, (D i).card ≤ m*(P i).card)
    (hn : Tendsto (fun i => (P i).card) f atTop)
    (hh : ∀ k : ℕ, ∀ᶠ i in f, k*H i ≤ (P i).card)
    (ha : ∀ᶠ i in f, ∀ w ∈ A i, Configuration (C i) (P i) (D i) (G i) (H i) w)
    (q : ℕ) : ∀ᶠ i in f, q*(A i).card < (P i).card^4 := by
  filter_upwards [hp, hg, hd, hn.eventually (eventually_ge_atTop (threshold q m B)),
    hh (cutoff q m B), ha] with i h₁ h₂ h₃ h₄ h₅ h₆
  exact configuration_few h₁ h₂ h₃ h₄ h₅ h₆

end Directions.BandGap.Lift
