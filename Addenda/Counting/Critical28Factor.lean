module

public import Addenda.Counting.Critical28Accept

/-!
# The multiplicity factor is computable from the support alone
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

def factor (T : Finset ℂ) (h : ℕ) (z : ℂ) :=
  if proj h T=layer (proj h T).card z then 2^(half (proj h T)-1) else (1:ℕ)

namespace Node

variable (s : Node T h z) (ht : UnitSet T) (hr : RigidChoice T)
include s ht

theorem pins (he : z=b*b) : (pinned (proj h T) b).card=factor T h z := by
  have hp := power_unit ht h
  have hd : ‖b‖=1 := by
    have hl := s.norm ht
    rw [he,←pow_two,norm_pow] at hl
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (2:ℕ)≠0)).mp
      (by rw [hl,one_pow])
  unfold factor
  rcases s.kind with hc|hc
  · rw [ite_eq_left hc.eqn]
    have hw : 2*half (proj h T)-1=(proj h T).card := by
      unfold half;obtain ⟨m,hm⟩ := s.odd;omega
    exact pinned_odd_full (k:=half (proj h T)) hd (by have := s.wide;omega) (by rw [hw,pow_two,←he];exact hc.eqn)
  have hn : proj h T≠layer (proj h T).card z := fun h =>
    layer_not_rigid (by have := s.wide;omega) (unit_ne (s.norm ht)) h (hc.rigid hp s.odd)
  rw [ite_eq_right hn]
  rw [he] at hc
  exact hc.pins hp s.odd s.wide

theorem rise (hx : Solution X (slice h T z)) : ∃ A, Solution A T := by
  obtain ⟨b,_,hb⟩ := square_root (s.norm ht)
  rw [pow_two] at hb
  obtain ⟨c,hc,he⟩ := anchor_for (h:=h) (b:=b) hx
    (fun _ hv => (in_slice.mp hv).2.trans hb.symm)
  have hz : z=c*c := by rcases hc with rfl|rfl <;> simp only [neg_mul_neg,hb]
  have hh : 0<(pinned (proj h T) c).card := by
    rw [s.pins ht hz];unfold factor;split <;> positivity
  obtain ⟨Y,hY⟩ := card_pos.mp hh
  obtain ⟨hy,hy'⟩ := (in_pinned (power_unit ht h) s.odd).mp hY
  have hv := assemble_solution (U:=proj h T) s.pos hy hy' hx he
  rw [←hz,s.join] at hv
  exact ⟨_,hv⟩

include hr

theorem rigid : RigidChoice (slice h T z) := by
  intro c hc
  obtain ⟨x,hx⟩ := s.nonempty
  have he := (in_slice.mp (hc _ hx)).2
  rw [mul_pow,(in_slice.mp hx).2] at he
  have hc' := mul_right_cancel₀ (unit_ne (s.norm ht)) (he.trans (one_mul _).symm)
  apply hr
  intro y hy
  by_cases hw : y^h=z
  · exact slice_sub (hc _ (in_slice.mpr ⟨hy,hw⟩))
  apply s.join.subset
  rw [in_assemble s.pos,mul_pow,hc',one_mul]
  exact .inl ⟨hw,in_proj.mpr ⟨_,hy,rfl⟩⟩

theorem exact_count (ho : Odd T.card) :
    (catalogue T).card=(catalogue (slice h T z)).card * factor T h z := by
  rcases (catalogue T).eq_empty_or_nonempty with hz|⟨A,hA⟩
  · have he : catalogue (slice h T z)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨A,ha⟩ := s.rise ht ((in_catalogue (slice_unit ht _ _) s.odd_slice).mp hx)
      exact notMem_empty _ (hz.subset ((in_catalogue ht ho).mpr ha))
    rw [hz,he,card_empty,zero_mul]
  have f := (in_catalogue ht ho).mp hA
  obtain ⟨b,hb,he⟩ := s.root ht hr f
  rw [catalogue_recursion hb f hr s.group (fun _ hi => s.uniform ht hr hi),s.pins ht he,←he]

end Node

end Critical

end Bands
end Directions
