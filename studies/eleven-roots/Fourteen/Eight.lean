/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Paired

/-!
# Eight vertices force the base order thirty in every extremal model
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

namespace Cosets

variable {A X : Finset ℂ} {z c w : ℂ} {h : ℕ} {i : Fin 5}

/-- In each triple the first two entries form an edge of a perfect matching.
The third raises the ratio of their vertices to a primitive thirtieth root. -/
def schedule (i : Fin 5) : Finset (ℕ × ℕ × ℕ) :=
  if i = 0 then {(0,2,1),(4,6,1),(12,38,7),(16,30,13),(22,48,7),(44,58,13),(54,56,1)} else
  if i = 1 then {(0,1,2),(3,5,1),(7,21,13),(11,49,19),(30,59,58),(39,53,13),(55,57,1)} else
  if i = 2 then {(0,7,26),(11,25,13),(17,30,14),(21,43,11),(27,49,11),(33,35,1),(39,53,13)} else
  if i = 3 then {(0,1,2),(5,27,11),(9,11,1),(17,43,7),(30,59,58),(33,55,11),(49,51,1)} else
  {(0,13,14),(5,27,11),(21,23,1),(29,31,1),(30,47,46),(33,55,11),(37,39,1)}

set_option maxHeartbeats 1500000 in
theorem scheduled (i : Fin 5) :
    (schedule i).card = 7 ∧
    (∀ a ∈ labels i, ∃ t ∈ schedule i, a=t.1 ∨ a=t.2.1) ∧
    (∀ t ∈ schedule i, (t.2.1*t.2.2)%60 = (t.1*t.2.2+2)%60) := by
  fin_cases i <;> decide +kernel

theorem order_of_edge (hw : IsPrimitiveRoot w 60) (hz : z ≠ 0)
    {a b d : ℕ} (he : (b*d)%60=(a*d+2)%60)
    (hp : (z*w^a)^h=(z*w^b)^h) : 30 ∣ h := by
  have hs := congrArg (fun n : ℕ => w^n) he
  change w^((b*d)%60) = w^((a*d+2)%60) at hs
  rw [phase_power hw,phase_power hw,pow_add,pow_mul,pow_mul] at hs
  rw [mul_pow,mul_pow] at hp
  have hh := mul_left_cancel₀ (pow_ne_zero h hz) hp
  have hn := pow_ne_zero h (pow_ne_zero d (pow_ne_zero a (hw.ne_zero (by decide))))
  have hm : w^(2*h)=1 := by
    apply mul_left_cancel₀ hn
    rw [mul_one,pow_mul w 2,←mul_pow,←hs,←pow_mul,mul_comm d h,pow_mul,←hh,←pow_mul,mul_comm,pow_mul]
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (hw.dvd_of_pow_eq_one _ hm)

theorem model_order (hw : IsPrimitiveRoot w 60) (hz : z ≠ 0)
    (ha : X ⊆ (model w i).image (z*·)) (hc : 8 ≤ X.card)
    (hs : ∀ x ∈ X, x^h=c) : 30 ∣ h := by
  by_contra hn
  let f := fun t : ℕ × ℕ × ℕ =>
    if z*w^t.1 ∈ X then z*w^t.1 else z*w^t.2.1
  have he : X ⊆ (schedule i).image f := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (ha hx)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨t,ht,rfl|rfl⟩ := (scheduled i).2.1 a ha
    · exact mem_image.mpr ⟨_,ht,ite_eq_left hx⟩
    have h : z*w^t.1 ∉ X := fun hm => hn
      (order_of_edge hw hz ((scheduled i).2.2 t ht) ((hs _ hm).trans (hs _ hx).symm))
    exact mem_image.mpr ⟨_,ht,ite_eq_right h⟩
  have := (card_le_card he).trans (card_image_le.trans_eq (scheduled i).1)
  omega

end Cosets

theorem Extremal.order_of_eight {A X : Finset ℂ} {h : ℕ} {c : ℂ}
    (ha : Extremal A) (hx : X ⊆ A) (hc : 8 ≤ X.card) (hs : ∀ x ∈ X, x^h=c) :
    30 ∣ h := by
  have hw := Apex.edge_root (by decide : 0 < 60)
  obtain ⟨i,z,⟨k,hk,he⟩,rfl⟩ := (extremal_iff hw).mp ha
  exact Cosets.model_order hw (unit_ne (norm_eq_one_of_pow_eq_one he hk.ne')) hx hc hs

end Fourteen
