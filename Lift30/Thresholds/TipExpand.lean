/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipTemplate
/-!
# Expansion of a finite template and the singleton case
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


theorem expand_image (ha : ‖a‖=1) (hr : 0<r) (hu : UnitSet A) :
    (expand a r A).image (·^r)=stamp (a^r) A := by
  have hv := stamp_unit (show ‖a^r‖=1 by rw [norm_pow,ha,one_pow]) hu
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_lift hr).mp hx
  intro hz
  obtain ⟨x,rfl⟩ := root_exists hr (unit_ne (hv _ hz))
  exact mem_image.mpr ⟨x,(mem_lift hr).mpr hz,rfl⟩

theorem expand_period (a : ℂ) (hr : 0<r) (A : Finset ℂ) : Periodic (expand a r A) r := by
  intro w hw z hz
  rw [expand,mem_lift hr,mul_pow,(mem_roots hr).mp hw,one_mul]
  exact (mem_lift hr).mp hz

theorem Template.count (p : Template d A) (ha : ‖a‖=1) (hr : 0<r) :
    (expand a r A).card=A.card*r := by
  have hu := stamp_unit (show ‖a^r‖=1 by rw [norm_pow,ha,one_pow]) p.unit
  rw [expand,card_lift hr hu,stamp_card (pow_ne_zero _ (unit_ne ha))]

theorem Template.patch (p : Template d A) (ha : ‖a‖=1) (hr : 5≤r) :
    Patch (expand a r A) a r (r*d) := by
  have hp : 0<r := by omega
  have hn := pow_ne_zero r (unit_ne ha)
  have hi := mul_ne_zero hn hn
  have hm := Nat.mul_pos hp p.pos
  have hu := (stamp_unit (show ‖a^r‖=1 by rw [norm_pow,ha,one_pow]) p.unit).lifted hp
  let E := expand a r A
  have hq : (E*E).image (·^r)=stamp (a^r*a^r) (A*A) := by
    rw [power_square,expand_image ha hp p.unit,stamp_square]
  have ht := periodic_square (expand_period a hp A)
  refine ⟨ha,hr,hm,dvd_mul_right _ _,?_,expand_period a hp A,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,hz'⟩ := mem_image.mp ((mem_lift hp).mp hz)
    rw [mem_layer hm (unit_ne ha),pow_mul,←hz',mul_pow,(mem_roots p.pos).mp (p.sub hx),
      one_mul,pow_mul]
  · apply ht.exact hp
    rw [hq]
    intro c hc
    rw [stamp_invariant hi] at hc
    refine p.free c ?_ hc
    obtain ⟨x,hx⟩ := p.nonempty
    have h := unit_ne (roots_unit p.pos (p.square_sub (hc _ (mul_mem_mul hx hx))))
    exact left_ne_zero_of_mul h
  · have hv : UnitSet (E*E) := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      rw [norm_mul,hu _ hx,hu _ hy,one_mul]
    rw [ht.count hp hv,hq,stamp_card hi,p.count ha hp,←Nat.succ_mul,Nat.succ_eq_add_one,p.balance,mul_assoc]

theorem Patch.small (p : Patch E a r h) (hh : h<4*r) :
    ∃ x∈Directions.layer h a, E=Directions.layer r x := by
  obtain ⟨d,hd⟩ := p.divisor
  obtain ⟨A,ht,he,hc⟩ := p.project hd
  have hu : d≤3 := by
    by_contra! hj
    have := Nat.mul_le_mul_left r (show 4≤d by omega)
    omega
  rw [ht.small hu,one_mul] at hc
  obtain ⟨x,hx⟩ := p.nonempty
  have hn := unit_ne (p.unit _ hx)
  refine ⟨x,p.sub hx,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro y hy
    have hi := (mem_layer p.positive hn).mp hy
    have hv : y/x∈roots r := by
      rw [mem_roots p.positive,div_pow,hi,div_self (pow_ne_zero _ hn)]
    simpa only [div_mul_cancel₀ _ hn] using p.period _ hv x hx
  rw [card_layer p.positive hn,hc]

theorem Patch.full (p : Patch E a r r) : E=Directions.layer r a := by
  obtain ⟨x,hx,he⟩ := p.small (by have := p.large;omega)
  apply eq_of_subset_of_card_le p.sub
  rw [he,card_layer p.pos (unit_ne p.anchor),card_layer p.pos (unit_ne (layer_unit p.pos p.anchor hx))]

end Directions.BandGap.Lift.Drop.Tips
