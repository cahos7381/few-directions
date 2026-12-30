module

public import Addenda.Limits.TraceExact
public import Directions.NearMinimum.LinearAdjoin

/-!
# Two diameters determine a compulsory six-point trace
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open LinearBound

def diameters (A : Finset ℂ) : Finset (Finset ℂ) :=
  (A.filter (fun x => -x ∈ A)).image fun x => {x,-x}

def balanced (A : Finset ℂ) := (powersetCard 4 A).filter SymmetricAtZero

theorem mem_diam : X ∈ diameters A ↔ ∃ x ∈ A, -x ∈ A ∧ X = {x,-x} := by
  simp only [diameters,mem_image,mem_filter]
  exact ⟨fun ⟨x,h,e⟩ => ⟨x,h.1,h.2,e.symm⟩,fun ⟨x,h,h',e⟩ => ⟨x,⟨h,h'⟩,e.symm⟩⟩

theorem diam_of_point (hx : X ∈ diameters A) (hz : z ∈ X) : X = {z,-z} := by
  obtain ⟨x,_,_,rfl⟩ := mem_diam.mp hx
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · rfl
  rw [neg_neg,pair_comm]

theorem diam_sub (hx : X ∈ diameters A) : X ⊆ A := by
  obtain ⟨x,hx',hn,rfl⟩ := mem_diam.mp hx
  exact insert_subset hx' (singleton_subset_iff.mpr hn)

theorem diam_pair (A : Finset ℂ) : (↑(diameters A) : Set (Finset ℂ)).PairwiseDisjoint id := by
  intro X hx Y hy hn
  apply disjoint_left.mpr
  exact fun z h h' => hn ((diam_of_point hx h).trans (diam_of_point hy h').symm)

theorem diam_size (hz : 0 ∉ A) (hx : X ∈ diameters A) : X.card = 2 := by
  obtain ⟨x,hx',_,rfl⟩ := mem_diam.mp hx
  exact card_pair (fun e => hz ((neg_eq_self.mp e.symm) ▸ hx'))

theorem diam_decomp (A : Finset ℂ) :
    (diameters A).biUnion id = A.filter (fun x => -x ∈ A) := by
  ext z
  rw [mem_biUnion,mem_filter]
  constructor
  · rintro ⟨X,hx,hz⟩
    have hs := diam_sub hx
    rw [diam_of_point hx hz] at hs
    exact ⟨hs (by simp),hs (by simp)⟩
  rintro ⟨hz,hn⟩
  exact ⟨_,mem_diam.mpr ⟨z,hz,hn,rfl⟩,mem_insert_self ..⟩

theorem diam_count (hz : 0 ∉ A) :
    2*(diameters A).card + (A.filter (fun x => -x ∉ A)).card = A.card := by
  have h := card_filter_add_card_filter_not (s := A) (fun x => -x ∈ A)
  rw [←diam_decomp,card_biUnion (diam_pair A),sum_congr rfl
    (fun X h => show (id X).card = 2 from diam_size hz h),sum_const,smul_eq_mul,mul_comm] at h
  exact h

theorem diam_recover (hs : E ⊆ diameters A) : diameters (E.biUnion id) = E := by
  ext X
  constructor
  · intro hx
    obtain ⟨x,hx',_,rfl⟩ := mem_diam.mp hx
    obtain ⟨Y,hy,hm⟩ := mem_biUnion.mp hx'
    rwa [←diam_of_point (hs hy) hm]
  intro hx
  have hh : X ⊆ E.biUnion id := subset_biUnion_of_mem id hx
  obtain ⟨x,_,_,rfl⟩ := mem_diam.mp (hs hx)
  exact mem_diam.mpr ⟨x,hh (by simp),hh (by simp),rfl⟩


theorem balanced_card (hz : 0 ∉ A) :
    (balanced A).card = (diameters A).card.choose 2 := by
  have he : (powersetCard 2 (diameters A)).image (fun E => E.biUnion id) = balanced A := by
    ext X
    rw [mem_image,balanced,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨E,hE,rfl⟩
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hE
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro z hz
        obtain ⟨Y,hy,hm⟩ := mem_biUnion.mp hz
        exact diam_sub (hs hy) hm
      · have hd : (↑E : Set (Finset ℂ)).PairwiseDisjoint id :=
          fun _ hb _ hc => diam_pair A (hs hb) (hs hc)
        rw [card_biUnion hd,sum_congr rfl (fun X h => show (id X).card = 2 from
          diam_size hz (hs h)),sum_const,smul_eq_mul,hc]
      intro z hz
      obtain ⟨Y,hy,hm⟩ := mem_biUnion.mp hz
      refine mem_biUnion.mpr ⟨Y,hy,?_⟩
      rw [diam_of_point (hs hy) hm];simp
    rintro ⟨⟨hs,hc⟩,ht⟩
    have hn : X.filter (fun x => -x ∉ X) = ∅ :=
      filter_eq_empty_iff.mpr fun x hx h => h (ht x hx)
    have h := diam_count (show 0 ∉ X from fun h => hz (hs h))
    rw [hn,card_empty] at h
    refine ⟨diameters X,mem_powersetCard.mpr ⟨?_,by omega⟩,?_⟩
    · intro Y hy
      obtain ⟨x,hx,hnx,rfl⟩ := mem_diam.mp hy
      exact mem_diam.mpr ⟨x,hs hx,hs hnx,rfl⟩
    rw [diam_decomp]
    exact filter_true_of_mem ht
  rw [←he,card_image_of_injOn,card_powersetCard]
  intro E hE F hF hh
  exact (diam_recover (mem_powersetCard.mp hE).1).symm.trans
    ((congrArg diameters hh).trans (diam_recover (mem_powersetCard.mp hF).1))

end Trace

end Directions
