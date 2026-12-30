module

public import Addenda.Configurations.PeriodRangeFreeLine

/-!
# Constructing prescribed periods with a rigid base and a moving row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}
variable {η : ℕ → ι}
variable {X : S ⊕ Fin L → ℝ} {α : ℝ}

theorem rigid_create (hs : seed S d) (hc : S.card=r+1) : attained r 0 d := by
  obtain ⟨α,ha,hh⟩ := choose_mix (initialPos S d 0) (speed S 0)
    (show 0<1/((0:ℕ)+1:ℝ) by positivity)
  exact attain (by simp [hc]) (row_normal hs ha) (row_inj hs hh)
    (rigid_block hs α) (row_period hs hh)

theorem moving_create (hs : seed S d) (hc : S.card+(L+1)=r+1) : attained r 1 d := by
  obtain ⟨α,ha,hh⟩ := choose_mix (initialPos S d (L+1)) (speed S (L+1))
    (show 0<1/(((L+1:ℕ):ℝ)+1) by positivity)
  exact attain (by simpa using hc) (row_normal hs ha) (row_inj hs hh)
    (moving_block hs hh) (row_period hs hh)

theorem build (hd : 0<d) (hr : d≤2^r) (hq : q=0 → r+1≤d) : attained (r+q) q d := by
  obtain ⟨S,hs,hc⟩ := short_seed hd hr
  by_cases hl : r+1≤d
  · obtain ⟨T,ht,hk⟩ := hs.pad hc hl
    simpa using (rigid_create ht hk).more q
  have hp : 0<q := Nat.pos_of_ne_zero (fun h => hl (hq h))
  obtain ⟨T,ht,hk⟩ := hs.pad (r:=d) (by simpa using card_le_card hs.1) le_rfl
  have ha := moving_create (L:=r+1-d) (r:=r+1) ht (by omega)
  convert ha.more (q-1) using 1 <;> omega

theorem attained_iff : attained n q d ↔
    q≤n ∧ 0<d ∧ d≤2^(n-q) ∧ (q=0 → n+1≤d) := by
  refine ⟨attained.bounds,?_⟩
  rintro ⟨hn,hd,he,hq⟩
  have h := build (q:=q) hd he (by intro h;have := hq h;omega)
  rwa [Nat.sub_add_cancel hn] at h

end PeriodRange

end Directions
