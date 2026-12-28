module

public import Directions.NearMinimum.TwinIso

/-!
# Counting the fibres of the vertex-deletion map

The axial reflection has no fixed vertex. The perpendicular reflection
may have two. Every fibre has size four when each perpendicular
fixed point is counted twice.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

open Apex

variable {h r : ℕ} {p x y : ℂ} {D : Finset ℂ}

theorem Admissible.axis_eq (a : Admissible h r) :
    code (pole h r) = edge h^r := by
  rw [a.first.code_eq a.last a.different a.valid.nz,one_mul]

theorem mirror_product (p : ℂ) (hu : ‖x‖ = 1) : x * mirror p x = code p := by
  rw [mirror,mul_left_comm,unit_conj hu,mul_one]

theorem mirror_flip (p : ℂ) (hu : ‖x‖ = 1) : mirror p x = -x ↔ x^2 = -code p := by
  rw [←mul_right_inj' (unit_ne hu),mirror_product p hu,mul_neg,←sq]
  constructor <;> intro h <;> rw [h,neg_neg]

theorem Admissible.no_fixed (a : Admissible h r) (hx : x ∈ roots h) :
    mirror (pole h r) x ≠ x := by
  intro he
  have e := mirror_product (pole h r) (roots_unit a.pos hx)
  rw [he,←sq,a.axis_eq] at e
  exact no_axis_square a.pos a.even a.odd hx e

theorem orbit_small (hu : ‖x‖ = 1) (hs : x^2 = -code p) :
    orbit p x = {x,-x} := by
  ext y
  rw [mem_orbit,(mirror_flip _ hu).mpr hs,neg_neg,mem_insert,mem_singleton]
  tauto

theorem pair_card (hu : ‖x‖ = 1) : ({x,-x} : Finset ℂ).card = 2 :=
  card_pair (fun e => unit_ne hu (neg_eq_self.mp e.symm))

theorem Admissible.orbit_large (a : Admissible h r) (hx : x ∈ roots h)
    (hs : x^2 ≠ -code (pole h r)) : (orbit (pole h r) x).card = 4 := by
  let y := mirror (pole h r) x
  have hu := roots_unit a.pos hx
  have hv := roots_unit a.pos (a.valid.mirror_root hx)
  have h₁ : y ≠ x := a.no_fixed hx
  have h₂ : y ≠ -x := fun h => hs ((mirror_flip _ hu).mp h)
  have h₃ : -x ∉ ({y,-y} : Finset ℂ) := by
    rw [mem_insert,mem_singleton,neg_inj]
    exact not_or.mpr ⟨Ne.symm h₂,Ne.symm h₁⟩
  have h₄ : x ∉ ({-x,y,-y} : Finset ℂ) := by
    rw [mem_insert,mem_insert,mem_singleton]
    exact not_or.mpr ⟨fun e => unit_ne hu (neg_eq_self.mp e.symm),
      not_or.mpr ⟨Ne.symm h₁,fun e => h₂ (neg_eq_iff_eq_neg.mp e.symm)⟩⟩
  rw [orbit,card_insert_of_notMem h₄,card_insert_of_notMem h₃,pair_card hv]

theorem Valid.same_orbit (v : Valid h p) (hh : 8 ≤ h) (hx : x ∈ roots h)
    (hy : y ∈ orbit p x) : orbit p y = orbit p x := by
  ext w
  rw [←v.deletion_iff hh (v.orbit_sub hx hy),←v.deletion_iff hh hx,(v.deletion_iff hh hx).mpr hy]

theorem Admissible.weight (a : Admissible h r) (hh : 8 ≤ h) (hx : x ∈ roots h) :
    let p := pole h r
    (orbit p x).card + ((orbit p x).filter (fun y => y^2 = -code p)).card = 4 := by
  let p := pole h r
  have hu := roots_unit a.pos hx
  by_cases hs : x^2 = -code p
  · have he : ((orbit p x).filter (fun y => y^2 = -code p)) = orbit p x := by
      apply filter_true_of_mem
      intro y hy
      rw [orbit_small hu hs,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hs
      rw [neg_sq];exact hs
    dsimp only
    rw [he,orbit_small hu hs,pair_card hu]
  have hl := a.orbit_large hx hs
  have h0 : ((orbit p x).filter (fun y => y^2 = -code p)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have ht := a.valid.same_orbit hh hx hy
    have hv := roots_unit a.pos (a.valid.orbit_sub hx hy)
    have hc := congrArg Finset.card ht
    rw [orbit_small hv he,pair_card hv,hl] at hc
    omega
  dsimp only
  rw [h0,card_empty,hl]


open scoped Classical in
theorem Admissible.orbit_count (a : Admissible h r) (hh : 8 ≤ h) (hd : D ⊆ roots h)
    (hs : ∀ x ∈ D, orbit (pole h r) x ⊆ D) :
    4 * (D.image (deletion h (pole h r))).card =
      D.card + (D.filter (fun y => y^2 = -code (pole h r))).card := by
  let p := pole h r
  let f := deletion h p
  let w (y : ℂ) : ℕ := 1 + (if y^2 = -code p then 1 else 0)
  have total (S : Finset ℂ) : ∑ y ∈ S, w y =
      S.card + (S.filter (fun y => y^2 = -code p)).card := by
    rw [card_filter]
    simp [w,sum_add_distrib]
  have hf (b) (hb : b ∈ D.image f) : ∑ y ∈ D with f y = b, w y = 4 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    have he : D.filter (fun y => f y = f x) = orbit p x := by
      ext y
      rw [mem_filter,eq_comm (a := f y),show f x = f y ↔ y ∈ orbit p x from
        a.valid.deletion_iff hh (hd hx)]
      exact and_iff_right_of_imp (fun hy => hs _ hx hy)
    rw [he,total]
    exact a.weight hh (hd hx)
  calc
    _ = ∑ _ ∈ D.image f, (4 : ℕ) := by rw [sum_const,nsmul_eq_mul,mul_comm];rfl
    _ = ∑ b ∈ D.image f, ∑ y ∈ D with f y = b, w y :=
      sum_congr rfl (fun b hb => (hf _ hb).symm)
    _ = ∑ y ∈ D, w y := sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem f hx) w
    _ = _ := total D

theorem Valid.inner_sub (v : Valid h p) : innerPoints (config h p) ⊆ roots h := by
  rw [v.inner_eq]
  exact union_subset (fun _ hx => (mem_arc.mp hx).1) (fun _ hx => (mem_arc.mp hx).1)

theorem Valid.same_interior (v : Valid h p) (hx : x ∈ roots h) (hy : y ∈ roots h)
    (he : deletion h p x = deletion h p y) :
    x ∈ innerPoints (config h p) ↔ y ∈ innerPoints (config h p) := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hs := card_inner_image F ((config h p).erase x)
  rw [hF,v.erase_eq hx,v.erase_eq hy] at hs
  by_cases h₁ : x ∈ innerPoints (config h p) <;> by_cases h₂ : y ∈ innerPoints (config h p)
  · exact iff_of_true h₁ h₂
  · have hc := card_pos.mpr ⟨_,h₁⟩
    rw [card_erase_of_mem h₁,erase_eq_of_notMem h₂] at hs
    omega
  · have hc := card_pos.mpr ⟨_,h₂⟩
    rw [card_erase_of_mem h₂,erase_eq_of_notMem h₁] at hs
    omega
  exact iff_of_false h₁ h₂

end Twin

end Directions
