/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticEight
public import Lift30.Fields.ArithmeticPoleCount

/-!
# A lone tangent incurs the cost of the axis direction
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

open scoped ComplexConjugate

theorem second_contact (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hx : x∈hits h p) (ht : partner p x=x) (hc : code p∈Directions.roots h) :
    exceptional h p := by
  let y := code p*x⁻¹
  have hx' := (mem_hits.mp hx).1
  have hu := roots_unit hh hx'
  have hn := unit_ne hu
  have hy : y∈Directions.roots h := mul_mem_roots hh hc (inv_mem_roots hh hx')
  have hv := roots_unit hh hy
  have hxy : x*y*conj p=p := by
    rw [show y=code p*x⁻¹ from rfl,code]
    have hp' : conj p ≠ 0 := by simpa using hp
    field_simp
  have hq := hit_chord hh ho hx
  rw [ht,Through] at hq
  have he : (x+y)*conj p=2 := by
    apply mul_left_cancel₀ hn
    linear_combination hq+hxy
  have ht' : Through p y y := by
    unfold Through
    linear_combination y*he-hxy
  have hw : partner p y=y := ht'.partner_eq hv ho
  have hy' : y∈hits h p := by
    rw [mem_hits,hw]
    exact ⟨hy,hy,fun e => unit_ne hv (neg_eq_self.mp e.symm)⟩
  refine Or.inr ⟨x,hx,y,hy',?_,ht,hw⟩
  intro e
  have hd : p=x := by
    rw [←e] at hxy
    linear_combination (hq-hxy)/2
  exact ho (hd ▸ hu)

def tangents (h : ℕ) (p : ℂ) := (hits h p).filter fun x => partner p x=x

theorem charge (hh : 0<h) (hv : Even h) (hp : p≠0) (ho : ‖p‖≠1)
    (ha : ¬exceptional h p) : (tangents h p).card ≤ extra h p true := by
  have hc : (tangents h p).card ≤ 1 := by
    by_contra! hn
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact ha (Or.inr ⟨x,hx,y,hy,hxy,hx',hy'⟩)
  unfold extra
  split
  · exact hc
  next hd =>
    by_contra! hn
    have he : code p∈Directions.layer h (-1) := by simpa using hd
    obtain ⟨z,hz,e⟩ := mem_image.mp he
    have hc' : code p∈Directions.roots h := by
      rw [←e,neg_one_mul,mem_roots hh,hv.neg_pow]
      exact (mem_roots hh).mp hz
    obtain ⟨x,hx⟩ := card_pos.mp hn
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact ha (second_contact hh hp ho hx ht hc')

namespace Shape
variable (o : Shape h A p true)
include o

theorem retained : A∩Fu.ends h p=A∩hits h p := by
  have hg : General (insert (-p) (insert p A)) := o.general
  ext x
  simp only [mem_inter,Fu.ends,mem_filter,mem_hits]
  refine ⟨fun ⟨hx,hr,hm⟩ => ⟨hx,hr,hm,?_⟩,fun ⟨hx,hr,hm,_⟩ => ⟨hx,hr,hm⟩⟩
  intro e
  have hux := roots_unit o.pos hr
  exact axis_forbidden hg (mem_insert_of_mem (mem_insert_self ..)) o.off
    (mem_insert_of_mem (mem_insert_of_mem hx)) hux (.inr (mem_insert_self ..)) o.nonzero
    ((eq_div_iff (by simpa using o.nonzero : (starRingEnd ℂ) p≠0)).mp
      ((Fu.diameter_iff hux o.nonzero o.off).mp e))

theorem from_front : 2*(A∩hits h p).card≤Fu.weight p (hits h p) :=
  contact_charge (o.clear.general o.off o.unit) (subset_insert ..) (mem_insert_self ..)
    o.off o.unit (fun _ hx => Fu.swap_hit o.pos o.off hx)

theorem from_back : 2*(A.image (-·)∩hits h p).card≤Fu.weight p (hits h p) := by
  have hu : UnitSet (A.image (-·)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [norm_neg]; exact o.unit _ hy
  have hc : safe (A.image (-·)) p := by
    intro x hx hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,e⟩ := mem_image.mp hy
    have he := through_partner (show ‖-z‖=1 by rw [norm_neg];exact o.unit _ hz) o.off
    rw [←e,Through] at he
    have hf : Through (-p) z w := by
      unfold Through
      rw [map_neg]
      linear_combination -he
    have hq := hf.partner_eq (o.unit _ hz) o.right_off
    exact e.symm.trans (congrArg Neg.neg
      (hq.symm.trans ((o.back rfl).2.1 _ hz (by rwa [hq]))))
  exact contact_charge (hc.general o.off hu) (subset_insert ..) (mem_insert_self ..)
    o.off hu (fun _ hx => Fu.swap_hit o.pos o.off hx)

end Shape

end External

end Directions.BandGap.Lift.Drop.Gram.Window
