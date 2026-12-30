/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfGlobal

/-!
# An exact incidence count for several exceptional antipodal classes
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open _root_.Directions.Chord LinearBound

variable {P A I Z S : Finset ℂ} {p : ℂ} {D : ℕ}

/-- Directions of a fan which do not already occur among the chords. -/
def rays (P A : Finset ℂ) (p : ℂ) : Finset ℂ :=
  (targets P A p).image (fan p) \ codes A

/-- The old directions of a fan, counted with their vertex multiplicity. -/
def oldVertices (P A : Finset ℂ) (p : ℂ) : Finset ℂ :=
  (targets P A p).filter fun x => fan p x∈codes A

/-- Every fan after the first contributes one unit of excess at a shared direction. -/
def excess (I : Finset ℂ) (R : ℂ → Finset ℂ) : ℕ :=
  ∑ d ∈ I.biUnion R, ((I.filter fun p => d∈R p).card-1)

/-- Exceptional-to-exceptional directions not yet seen. -/
def extra (P A I : Finset ℂ) : Finset ℂ :=
  codes (P\A) \ (codes A ∪ I.biUnion (rays P A))

theorem incidence (I : Finset ℂ) (R : ℂ → Finset ℂ) :
    (I.biUnion R).card + excess I R = ∑ p∈I, (R p).card := by
  calc
    _ = ∑ d∈I.biUnion R, (I.filter fun p => d∈R p).card := by
      rw [excess,←sum_const_nat (s:=I.biUnion R) (m:=1) (f:=fun _ => 1)
        (fun _ _ => rfl) |>.trans (Nat.mul_one _),←sum_add_distrib]
      refine sum_congr rfl ?_
      intro d hd
      obtain ⟨p,hp,h⟩ := mem_biUnion.mp hd
      have := card_pos.mpr (show (I.filter fun p => d∈R p).Nonempty from
        ⟨_,mem_filter.mpr ⟨hp,h⟩⟩)
      omega
    _ = _ := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro p hp
      rw [←card_filter]
      congr 1
      exact filter_mem_eq_inter.trans (inter_eq_right.mpr (subset_biUnion_of_mem R hp))

theorem fan_exact (ho : ‖p‖≠1) (hu : ∀ x∈S, ‖x‖=1) (hz : codes S ⊆ Z) :
    (S.image (fan p) \ Z).card + (S.filter fun x => fan p x∈Z).card = S.card := by
  let T := S.filter fun x => fan p x∉Z
  have he : (S.image (fan p) \ Z) = T.image (fan p) := by
    ext d
    simp only [T,mem_sdiff,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hn⟩
      exact ⟨x,⟨hx,hn⟩,rfl⟩
    rintro ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hn⟩
  have hi : Set.InjOn (fan p) ↑T := by
    intro x hx y hy hxy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hy := (mem_filter.mp hy).1
    by_contra hne
    apply hx'
    rw [fan_chord (p:=p) (x:=x) (y:=y) (fun e => ho (e.symm ▸ hu _ hx))
      (fun e => ho (e.symm ▸ hu _ hy)) hne hxy]
    exact hz (code_sub_mem hy hx (Ne.symm hne))
  rw [he,card_image_of_injOn hi,add_comm]
  exact card_filter_add_card_filter_not ..

namespace Circular

theorem target_unit (c : Circular P A D) (p : ℂ) :
    ∀ x∈targets P A p, ‖x‖=1 := by
  intro x hx
  unfold targets at hx
  split at hx
  · rcases Trim.mem_both.mp hx with h|h
    · exact c.core.onCurve x h
    rw [←norm_neg];exact c.core.onCurve _ h
  exact c.core.onCurve _ hx

theorem directions (c : Circular P A D) (hi : I⊆(P\A).erase 0)
    (hc : ∀ x∈(P\A).erase 0, x∈I ∨ -x∈I)
    (h0 : 0∈P → ∀ x∈A, code x∈codes A) :
    codes P = (codes A ∪ I.biUnion (rays P A)) ∪ codes (P\A) := by
  let Z := (codes A ∪ I.biUnion (rays P A)) ∪ codes (P\A)
  have seen (p) (hp : p∈I) (x) (hx : x∈targets P A p) : fan p x∈Z := by
    refine mem_union_left _ ?_
    by_cases h : fan p x∈codes A
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨mem_image_of_mem _ hx,h⟩⟩)
  have cross (x) (hx : x∈A) (y) (hy : y∈P\A) : code (x-y)∈Z := by
    by_cases h : y=0
    · subst y
      rw [sub_zero]
      exact mem_union_left _ (mem_union_left _ (h0 (mem_sdiff.mp hy).1 x hx))
    rcases hc _ (mem_erase.mpr ⟨h,hy⟩) with hi|hi
    · exact seen y hi x (Wheel.Shape.cover _ _ _ hx)
    have hn : -x∈targets P A (-y) := by
      rw [targets,ite_eq_left (show - -y∈P by rw [neg_neg];exact (mem_sdiff.mp hy).1),Trim.mem_both]
      exact Or.inr (by rwa [neg_neg])
    have ht := seen _ hi _ hn
    rwa [fan,neg_sub_neg,code_sub_swap] at ht
  refine Subset.antisymm ?_ (union_subset (union_subset (codes_mono c.core.sub) ?_)
    (codes_mono sdiff_subset))
  · intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
    by_cases h : x∈A
    · by_cases h' : y∈A
      · exact mem_union_left _ (mem_union_left _ (code_sub_mem h h' hne))
      exact cross x h y (mem_sdiff.mpr ⟨hy,h'⟩)
    by_cases h' : y∈A
    · rw [code_sub_swap]
      exact cross y h' x (mem_sdiff.mpr ⟨hx,h⟩)
    exact mem_union_right _ (code_sub_mem (mem_sdiff.mpr ⟨hx,h⟩) (mem_sdiff.mpr ⟨hy,h'⟩) hne)
  intro d hd
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp hd
  exact c.target_seen (hi hp) (mem_sdiff.mp h).1

theorem identity (c : Circular P A D) (hi : I⊆(P\A).erase 0)
    (hn : I.card=D) (hc : ∀ x∈(P\A).erase 0, x∈I ∨ -x∈I)
    (h0 : 0∈P → ∀ x∈A, code x∈codes A)
    (ht : ∀ p∈I, codes (targets P A p) ⊆ codes A) :
    (codes P).card + (∑ p∈I, (oldVertices P A p).card) + excess I (rays P A) =
      (codes A).card + D*A.card + (twins P I).card * imbalance A + (extra P A I).card := by
  have he := c.directions hi hc h0
  have hu (A B : Finset ℂ) : A ∪ B = (B\A) ∪ A := by
    ext x
    simp only [mem_union,mem_sdiff]
    tauto
  rw [hu] at he
  have hd : Disjoint (codes A) (I.biUnion (rays P A)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨p,_,hh⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp hh).2 hd
  have hz : (codes P).card = (extra P A I).card +
      ((codes A).card + (I.biUnion (rays P A)).card) := by
    rw [he,card_union_of_disjoint sdiff_disjoint,card_union_of_disjoint hd];rfl
  have hs : ∑ p∈I, ((rays P A p).card + (oldVertices P A p).card) =
      ∑ p∈I, (targets P A p).card :=
    sum_congr rfl (fun p hp => fan_exact (c.core.offCurve p (mem_erase.mp (hi hp)).2)
      (c.target_unit p) (ht p hp))
  rw [sum_add_distrib,targets_sum,hn] at hs
  have := incidence I (rays P A)
  omega

end Circular
end HalfFan

end Directions.BandGap.Lift

