/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleBetween

/-!
# Heavy angular intervals at one observer
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)}

def sector (P : Finset ℂ) (S : ℕ) (p : ℂ) (k : ℕ) :=
  P.filter fun z => Close 1 k (tick P p z/S)

theorem sector_mem (hz : z ∈ P) (hs : 0 < S) (ht : Close S t (tick P p z)) :
    z ∈ sector P S p (t/S) := by
  refine mem_filter.mpr ⟨hz,?_⟩
  obtain ⟨h₁,h₂⟩ := ht
  have ha := Nat.div_le_div_right (c:=S) h₁
  have hb := Nat.div_le_div_right (c:=S) h₂
  rw [Nat.add_div_right _ hs] at ha hb
  exact ⟨ha,hb⟩

theorem sector_sum (P : Finset ℂ) (S : ℕ) (p : ℂ) (J : Finset ℕ) :
    ∑ k ∈ J, (sector P S p k).card ≤ P.card*3 := by
  unfold sector
  simp only [card_filter]
  rw [sum_comm]
  apply le_trans (b:=∑ _z ∈ P, (3 : ℕ))
  · apply sum_le_sum
    intro z _
    rw [←card_filter]
    let i := tick P p z/S
    apply le_trans (b:=(Icc (i-1) (i+1)).card)
    · apply card_le_card
      intro j hj
      have hh : Close 1 j i := (mem_filter.mp hj).2
      unfold Close at hh
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    rw [Nat.card_Icc]
    omega
  rw [sum_const,smul_eq_mul]

def loaded (P : Finset ℂ) (S C : ℕ) :=
  (P ×ˢ bins (lines P).card S).filter fun b => C*S < (sector P S b.1 b.2).card

theorem loaded_size (P : Finset ℂ) (S C : ℕ) :
    (loaded P S C).card*(C*S) ≤ 3*P.card^2 := by
  let J := bins (lines P).card S
  calc
    _ = ∑ _ ∈ loaded P S C, C*S := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ b ∈ loaded P S C, (sector P S b.1 b.2).card :=
      sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ ∑ b ∈ P ×ˢ J, (sector P S b.1 b.2).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ _ ∈ P, P.card*3 := by
      rw [sum_product]
      exact sum_le_sum fun p _ => sector_sum P S p J
    _ = _ := by rw [sum_const,smul_eq_mul];ring

def Crowded (P : Finset ℂ) (S C : ℕ) (e : ℂ × ℂ) :=
  C*S < (sector P S e.1 (tick P e.1 e.2/S)).card

theorem crowded_charge (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : ∀ e ∈ E, Short P K e) (hb : ∀ e ∈ E, Crowded P S C e) :
    E.card*C ≤ K*(3*P.card^2) := by
  have h (e) (h : e ∈ E) : blockKey P S e ∈ loaded P S C :=
    mem_filter.mpr ⟨short_block (he e h) S,hb e h⟩
  calc
    E.card*C ≤ K*((loaded P S C).card*S)*C := Nat.mul_le_mul_right _ (charge_block hc hs he h)
    _ = K*((loaded P S C).card*(C*S)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (loaded_size P S C)

theorem crowded_observer (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : ∀ e ∈ E, Short P K e) (hb : ∀ e ∈ E, Crowded P S C e.swap) :
    E.card*C ≤ K*(3*P.card^2) := by
  rw [←card_image_of_injective E Prod.swap_injective]
  apply crowded_charge hc hs
  · intro e h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact (he f hf).swap
  intro e h
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  exact hb f hf

end Directions.BandGap.Lift.Angles
