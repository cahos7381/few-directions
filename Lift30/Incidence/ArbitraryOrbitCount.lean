/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryDeletion

/-!
# The number of deletion classes for a fixed extremal pole
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

variable {P : Finset ℂ} {B h : ℕ} {p x : ℂ}

def Axial (p x : ℂ) : Prop := x^2 = code p ∨ x^2 = -code p

theorem axial_iff (hx : ‖x‖ = 1) :
    Axial p x ↔ mirror p x = x ∨ mirror p x = -x := by
  have hp : x * mirror p x = code p := by
    rw [mirror,mul_left_comm,unit_conj hx,mul_one]
  have hn := unit_ne hx
  rw [← mul_right_inj' hn (b:=mirror p x) (c:=x),
    ← mul_right_inj' hn (b:=mirror p x) (c:= -x),hp,mul_neg,←sq]
  exact or_congr eq_comm (by rw [eq_neg_iff_add_eq_zero,eq_neg_iff_add_eq_zero,add_comm])

theorem small_orbit (hu : ‖x‖ = 1) (hs : Axial p x) : orbit p x = {x,-x} := by
  ext z
  rw [mem_orbit,mem_insert,mem_singleton]
  rcases (axial_iff hu).mp hs with h|h <;> rw [h] <;> (try rw [neg_neg]) <;> tauto

theorem axial_card (p : ℂ) (h : ℕ) : ((roots h).filter (Axial p)).card ≤ 4 := by
  have aux (z : ℂ) : ((roots h).filter fun x => x^2 = z).card ≤ 2 := by
    let U := (roots h).filter fun x => x^2=z
    rcases eq_empty_or_nonempty U with he|⟨x,hx⟩
    · change U.card ≤ 2
      rw [he,card_empty];decide
    have hs : U ⊆ {x,-x} := by
      intro y hy
      rw [mem_insert,mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)
    exact (card_le_card hs).trans card_le_two
  have ht : (roots h).filter (Axial p) = ((roots h).filter fun x => x^2=code p) ∪
      ((roots h).filter fun x => x^2= -code p) := by
    ext z
    simp only [mem_filter,mem_union,Axial]
    tauto
  rw [ht]
  exact (card_union_le ..).trans (Nat.add_le_add (aux _) (aux _))

namespace Valid
variable (v : Valid h p)
include v

theorem orbit_size (hx : x ∈ roots h) :
    (orbit p x).card = if Axial p x then 2 else 4 := by
  have hu := v.unit _ hx
  split
  · rename_i hs
    rw [small_orbit hu hs]
    exact card_pair (fun h => unit_ne hu (neg_eq_self.mp h.symm))
  rename_i hn
  rw [axial_iff hu] at hn
  have ht := not_or.mp hn
  have hv := v.unit _ (v.orbit_sub hx (mem_orbit.mpr
    (Or.inr (Or.inr (Or.inl rfl))) : mirror p x ∈ orbit p x))
  have h₃ : -x ∉ ({mirror p x,-mirror p x} : Finset ℂ) := by
    rw [mem_insert,mem_singleton,neg_inj]
    exact not_or.mpr ⟨Ne.symm ht.2,Ne.symm ht.1⟩
  have h₄ : x ∉ ({-x,mirror p x,-mirror p x} : Finset ℂ) := by
    rw [mem_insert,mem_insert,mem_singleton]
    exact not_or.mpr ⟨fun e => unit_ne hu (neg_eq_self.mp e.symm),
      not_or.mpr ⟨Ne.symm ht.1,fun e => ht.2 (neg_eq_iff_eq_neg.mp e.symm)⟩⟩
  rw [orbit,card_insert_of_notMem h₄,card_insert_of_notMem h₃,
    card_pair (fun h => unit_ne hv (neg_eq_self.mp h.symm))]

theorem orbit_weight (hh : 9 ≤ h) (hx : x ∈ roots h) :
    (orbit p x).card + ((orbit p x).filter (Axial p)).card = 4 := by
  have ht := v.orbit_size hx
  by_cases hs : Axial p x
  · have he : (orbit p x).filter (Axial p) = orbit p x := by
      refine filter_true_of_mem ?_
      intro y hy
      rw [small_orbit (v.unit _ hx) hs,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hs
      rwa [Axial,neg_sq]
    rw [he,ht,ite_eq_left hs]
  have hn : (orbit p x).filter (Axial p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hr := v.orbit_sub hx hy
    have hf := v.fibre hh hx
    have hg := v.fibre hh hr
    have hxy := (mem_filter.mp (hf.symm ▸ hy : y ∈ (roots h).filter
      (fun z => deletion h p z = deletion h p x))).2
    rw [hxy,hf] at hg
    rw [hg,v.orbit_size hr,ite_eq_left he,ite_eq_right hs] at ht
    omega
  rw [hn,card_empty,ht,ite_eq_right hs]

theorem vertex_formula (hh : 9 ≤ h) :
    4*((roots h).image (deletion h p)).card = h+((roots h).filter (Axial p)).card := by
  let f := deletion h p
  let w (y : ℂ) : ℕ := 1 + (if Axial p y then 1 else 0)
  have total (S : Finset ℂ) : ∑ y ∈ S, w y =
      S.card + (S.filter (Axial p)).card := by
    rw [card_filter]
    simp [w,sum_add_distrib]
  have hf (b) (hb : b ∈ (roots h).image f) : ∑ y ∈ roots h with f y = b, w y = 4 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    unfold f
    rw [v.fibre hh hx,total]
    exact v.orbit_weight hh hx
  calc
    _ = ∑ _ ∈ (roots h).image f, (4 : ℕ) := by rw [sum_const,nsmul_eq_mul,mul_comm];rfl
    _ = ∑ b ∈ (roots h).image f, ∑ y ∈ roots h with f y = b, w y :=
      sum_congr rfl (fun b hb => (hf _ hb).symm)
    _ = ∑ y ∈ roots h, w y := sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem f hx) w
    _ = _ := by rw [total,card_roots v.pos]

end Valid

theorem Marked.vertex_classes (hm : Marked P B h p) (v : Valid h p) :
    ((roots h).image (deletion h p)).card = h/4+1 := by
  have hh : 9 ≤ h := by have := hm.order;have := v.pos;omega
  have hc := v.vertex_formula hh
  have ht := axial_card p h
  unfold Marked at hm
  split at hm
  · obtain ⟨u,hu,r,he,hr,_,_⟩ := hm
    have hn : r ≠ 0 := right_ne_zero_of_mul (he.symm.trans_ne v.nz)
    have hs : Axial p u := Or.inl (by
      rw [he,code_mul,code_unit (v.unit _ hu),code,hr,div_self hn,mul_one])
    have hp := card_pos.mpr (show ((roots h).filter (Axial p)).Nonempty from
      ⟨u,mem_filter.mpr ⟨hu,hs⟩⟩)
    omega
  obtain ⟨_,_,_,_,_,_,⟨k,hk,ho⟩,_⟩ := hm
  rw [Nat.odd_iff] at ho
  omega

theorem Marked.deletion_classes (hm : Marked P B h p) (v : Valid h p) :
    ((points h p).image (deletion h p)).card = h/4+3 := by
  have hh : 9 ≤ h := by have := hm.order;have := v.pos;omega
  rw [v.other_deletions hh,hm.vertex_classes v]


end Wheel

end Directions.BandGap.Lift

