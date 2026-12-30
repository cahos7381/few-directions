/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticAxisCharge

/-!
# Charging the two pencils to disjoint sets of deleted vertices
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

namespace Shape
variable (o : Shape h A p true)
include o

theorem disjoint_holes (ha : ¬exceptional h p) :
    (hits h p).card ≤ (Directions.roots h \ A).card + (tangents h p).card := by
  let U := hits h p \ A
  let V := hits h p \ A.image (-·)
  have hd : Disjoint U (V.image (-·)) := by
    apply disjoint_left.mpr
    intro x hu hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ha (Or.inl ⟨_,(mem_sdiff.mp hy).1,(mem_sdiff.mp hu).1⟩)
  have hs : U ∪ V.image (-·) ⊆ Directions.roots h \ A := by
    intro x hx
    rcases mem_union.mp hx with hu|hv
    · obtain ⟨he,hn⟩ := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨(mem_hits.mp he).1,hn⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨he,hn⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨?_,fun h => hn (mem_image.mpr ⟨_,h,neg_neg y⟩)⟩
    rw [mem_roots o.pos,(o.back rfl).1.neg_pow]
    exact (mem_roots o.pos).mp (mem_hits.mp he).1
  have hu := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injective _ neg_injective] at hu
  unfold U V at hu
  have h₁ := card_sdiff_add_card_inter (hits h p) A
  have h₂ := card_sdiff_add_card_inter (hits h p) (A.image (-·))
  rw [inter_comm] at h₁ h₂
  have h₃ := o.from_front
  have h₄ := o.from_back
  unfold Fu.weight at h₃ h₄
  unfold tangents
  omega

theorem back_retained : rim A true∩Fu.ends h p=rim A true∩hits h p := by
  have hg : General (insert (-p) (insert p A)) := o.general
  ext x
  simp only [mem_inter,Fu.ends,mem_filter,mem_hits]
  refine ⟨fun ⟨hx,hr,hm⟩ => ⟨hx,hr,hm,?_⟩,fun ⟨hx,hr,hm,_⟩ => ⟨hx,hr,hm⟩⟩
  intro e
  have hux := roots_unit o.pos hr
  have hu := (eq_div_iff (by simpa using o.nonzero : (starRingEnd ℂ) p≠0)).mp
    ((Fu.diameter_iff hux o.nonzero o.off).mp e)
  rcases mem_union.mp hx with h|h
  · exact axis_forbidden hg (mem_insert_of_mem (mem_insert_self ..)) o.off
      (mem_insert_of_mem (mem_insert_of_mem h)) hux (.inr (mem_insert_self ..)) o.nonzero hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  rw [neg_sq] at hu
  exact axis_forbidden hg (mem_insert_of_mem (mem_insert_self ..)) o.off
    (mem_insert_of_mem (mem_insert_of_mem hy)) (o.unit _ hy) (.inr (mem_insert_self ..)) o.nonzero hu

theorem enlargement (he : (codes (cloud A p true)).card+s=2*(cloud A p true).card)
    (hb : A⊆B) (hs : B⊆rim A true) (hg : General (insert p B)) :
    (Directions.roots h \ A).card+s+extra h p true+(B.card-A.card)≤4+(B∩hits h p).card ∧
    2*(B∩hits h p).card≤Fu.weight p (hits h p) := by
  have hi := card_le_card (show B\hits h p ⊆ rim A true\hits h p from
    sdiff_subset_sdiff hs Subset.rfl)
  have hc := o.count
  rw [o.back_retained] at hc
  have hj := o.card
  simp only [ite_true] at hj
  have hh := card_sdiff_add_card_eq_card o.sub
  rw [card_roots o.pos] at hh
  have := card_sdiff_add_card_inter B (hits h p)
  have := card_sdiff_add_card_inter (rim A true) (hits h p)
  have := card_le_card hb
  exact ⟨by omega,contact_charge hg (subset_insert ..) (mem_insert_self ..) o.off
    (fun _ hx => roots_unit o.pos (o.rim_roots (hs hx)))
    (fun _ hx => Fu.swap_hit o.pos o.off hx)⟩

theorem deleted (he : (codes (cloud A p true)).card+s=2*(cloud A p true).card)
    (hb : A⊆B) (hs : B⊆rim A true) (hg : General (insert p B)) :
    (Directions.roots h \ A).card+s+(B.card-A.card)≤8 ∧
    (if exceptional h p then extra h p true else s+(B.card-A.card))+
      (Directions.roots h \ A).card+s+(B.card-A.card)≤8 := by
  obtain ⟨h₁,h₂⟩ := o.enlargement he hb hs hg
  split
  next ha =>
    have := exceptional_bound o.pos o.nonzero o.off ha
    omega
  next ha =>
    have := o.disjoint_holes ha
    have := charge o.pos (o.back rfl).1 o.nonzero o.off ha
    unfold Fu.weight at h₂
    unfold tangents at *
    omega

theorem eight (he : (codes (cloud A p true)).card+s=2*(cloud A p true).card) :
    (Directions.roots h \ A).card+s≤8 := by
  have := (o.deleted he Subset.rfl rim_sub (o.clear.general o.off o.unit)).1
  omega

theorem asymmetric (he : (codes (cloud A p true)).card+s=2*(cloud A p true).card)
    (ha : ∃ x∈A, -x∉A) : (Directions.roots h \ A).card+s≤7 := by
  have hg : General (insert (-p) (insert p A)) := o.general
  obtain ⟨x,hx,hn,_,hb,_⟩ := Filling.asym_restore hg (mem_insert_of_mem (mem_insert_self ..))
    (mem_insert_self ..) o.nonzero o.off ((subset_insert ..).trans (subset_insert ..))
    o.pos (o.back rfl).1 o.regular ha
  have hs : insert x A⊆rim A true := insert_subset
    (mem_union_right _ (mem_image.mpr ⟨_,hn,neg_neg _⟩)) rim_sub
  have hc := (o.deleted he (subset_insert ..) hs hb).1
  rw [card_insert_of_notMem hx] at hc
  omega

end Shape

end External

end Directions.BandGap.Lift.Drop.Gram.Window
