/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramTable
/-!
# Geometric form of the four endpoint profiles
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes


theorem symmetric_hex (ha : ‖a‖=1) : Symmetric (Directions.layer 6 a) := by
  intro x hx
  rw [mem_layer (by decide) (unit_ne ha),Even.neg_pow (by decide : Even 6)]
  exact (mem_layer (by decide) (unit_ne ha)).mp hx

theorem Symmetric.diff (h : Symmetric A) (h' : Symmetric B) : Symmetric (A\B) := by
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨h _ hx,fun he => hx' (by simpa using h' _ he)⟩

theorem endpoint (ha : ‖a‖=1) (hs : Directions.layer 6 a⊆X) (hp : P⊆X) (hc : P.card+2=X.card) :
    PairEnd (tip P a 6) ↔ ∃ x∈Directions.layer 6 a, P=X\{x,-x} := by
  have hh := card_layer (by decide : 0<6) (unit_ne ha)
  have hv := symmetric_hex ha
  constructor
  · rintro ⟨hn,h⟩
    have hi := hv.diff h
    have ht : (Directions.layer 6 a \ tip P a 6).card=2 := by
      rw [card_sdiff_of_subset (show tip P a 6⊆Directions.layer 6 a from inter_subset_right),
        hh,hn]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(Directions.layer 6 a \ tip P a 6).card by omega)
    have hx' := (mem_sdiff.mp hx).1
    have hm : x≠-x := fun e =>
      unit_ne (layer_unit (by decide) ha hx') (neg_eq_self.mp e.symm)
    have hy : Directions.layer 6 a \ tip P a 6 ⊆ X\P := by
      intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨hs hy,fun h => hn (mem_inter.mpr ⟨h,hy⟩)⟩
    have he : ({x,-x} : Finset ℂ)=X\P := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hy hx,singleton_subset_iff.mpr (hy (hi _ hx))⟩)
      (by rw [card_sdiff_of_subset hp,card_pair hm];omega)
    exact ⟨x,hx',by rw [he,Finset.sdiff_sdiff_eq_self hp]⟩
  rintro ⟨x,hx,rfl⟩
  have hm : x≠-x := fun e =>
    unit_ne (layer_unit (by decide) ha hx) (neg_eq_self.mp e.symm)
  have he : tip (X\{x,-x}) a 6=Directions.layer 6 a \ {x,-x} := by
    ext z
    simp only [tip,mem_inter,mem_sdiff]
    have := @hs z
    tauto
  rw [he]
  refine ⟨?_,hv.diff ?_⟩
  · rw [card_sdiff_of_subset
      (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr (hv _ hx)⟩),hh,card_pair hm]
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl <;> simp

def EndLayer (a g : ℂ) (k : ℕ) (x : ℂ) :=
  x∈Directions.layer 6 a ∨ x∈Directions.layer 6 (a*g^(k-1))

/-- Complete stacks of pairs or squares, hexagons with one arbitrary
omission, or hexagons with one opposite pair removed from an end. -/
def Removal (P : Finset ℂ) (a g : ℂ) (h k : ℕ) : Prop :=
  ((h=2 ∨ h=4) ∧ P=stack a g h k) ∨
  (h=6 ∧ ∃ x∈stack a g 6 k, P=stack a g 6 k \ {x}) ∨
  (h=6 ∧ ∃ x, EndLayer a g k x ∧ P=stack a g 6 k \ {x,-x})

theorem Removal.sub (o : Removal P a g h k) : P⊆stack a g h k := by
  rcases o with ⟨_,rfl⟩|⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩
  · exact Subset.refl _
  · exact sdiff_subset
  exact sdiff_subset

theorem pair_iff (f : Corona.Frame a g 6 k) (hs : P⊆stack a g 6 k) :
    (P.card+2=k*6 ∧ (PairEnd (tip P a 6) ∨ PairEnd (flank P a g 6 k))) ↔
      ∃ x, EndLayer a g k x ∧ P=stack a g 6 k \ {x,-x} := by
  have hk := f.width
  have hl : Directions.layer 6 (a*g^(k-1))⊆stack a g 6 k :=
    Corona.Frame.layer_sub (by omega)
  constructor
  · rintro ⟨hc,h⟩
    rw [←f.stack_card] at hc
    rcases h with h|h
    · obtain ⟨x,hx,he⟩ := (endpoint f.anchor f.first_sub hs hc).mp h
      exact ⟨x,.inl hx,he⟩
    obtain ⟨x,hx,he⟩ := (endpoint (f.coord_unit _) hl hs hc).mp h
    exact ⟨x,.inr hx,he⟩
  rintro ⟨x,hx,he⟩
  have hu : ({x,-x} : Finset ℂ)⊆stack a g 6 k := by
    rcases hx with h|h
    · exact (insert_subset_iff.mpr
        ⟨h,singleton_subset_iff.mpr (symmetric_hex f.anchor _ h)⟩).trans f.first_sub
    exact (insert_subset_iff.mpr
      ⟨h,singleton_subset_iff.mpr (symmetric_hex (f.coord_unit _) _ h)⟩).trans hl
  have hn : x≠-x := fun e => unit_ne (f.unit x (hu (by simp))) (neg_eq_self.mp e.symm)
  have hc : P.card+2=(stack a g 6 k).card := by
    rw [he,card_sdiff_of_subset hu,card_pair hn,f.stack_card]
    omega
  refine ⟨hc.trans f.stack_card,?_⟩
  rcases hx with h|h
  · exact .inl ((endpoint f.anchor f.first_sub hs hc).mpr ⟨x,h,he⟩)
  exact .inr ((endpoint (f.coord_unit _) hl hs hc).mpr ⟨x,h,he⟩)

theorem removal_iff (f : Corona.Frame a g h k) (hs : P⊆stack a g h k) :
    Profile P a g h k ↔ Removal P a g h k := by
  constructor
  · rintro (⟨hh,hc⟩|⟨rfl,hc⟩|⟨rfl,hc⟩)
    · exact .inl ⟨hh,eq_of_subset_of_card_le hs (by rw [hc,f.stack_card])⟩
    · obtain ⟨x,hx⟩ := card_eq_one.mp (show (stack a g 6 k\P).card=1 by
        rw [card_sdiff_of_subset hs,f.stack_card];omega)
      have hi := mem_sdiff.mp (show x∈stack a g 6 k\P by rw [hx];simp)
      exact .inr (.inl ⟨rfl,x,hi.1,by rw [←hx,Finset.sdiff_sdiff_eq_self hs]⟩)
    exact .inr (.inr ⟨rfl,(pair_iff f hs).mp hc⟩)
  rintro (⟨hh,rfl⟩|⟨rfl,x,hx,rfl⟩|⟨rfl,hc⟩)
  · exact .inl ⟨hh,f.stack_card⟩
  · have := f.width
    exact .inr (.inl ⟨rfl,by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx),card_singleton,f.stack_card];omega⟩)
  exact .inr (.inr ⟨rfl,(pair_iff f hs).mpr hc⟩)

end Directions.BandGap.Lift.Drop.Gram
