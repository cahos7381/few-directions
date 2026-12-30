module

public import Addenda.Configurations.AxisPairs

/-!
# Overlap between the two ways to split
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

open Trim LinearBound
variable {p r : ℂ}

def core (A : Finset ℂ) := A.filter fun x => -x ∈ A

def overlap (A : Finset ℂ) (p : ℂ) := balanced A ∩ paired A p

def orbit4 (p x : ℂ) : Finset ℂ := {x,mate p x,-x,-mate p x}

theorem paired_at (ha : 0 ∉ A) (he : X ∈ paired A p) (hx : x ∈ X) :
    mate p x ∈ X ∧ x ≠ mate p x := by
  rw [←pair_image ha] at he
  obtain ⟨E,hE,rfl⟩ := mem_image.mp he
  obtain ⟨B,hb,hm⟩ := mem_biUnion.mp hx
  have h := (mem_powersetCard.mp hE).1 hb
  have hc := (mem_edges.mp h).2.1
  refine ⟨mem_biUnion.mpr ⟨B,hb,?_⟩,?_⟩
  · rw [edge_mate ha h hm];simp
  intro e
  rw [edge_mate ha h hm,←e,pair_eq_singleton,card_singleton] at hc
  omega

theorem Pair.zero (q : Pair O A u (-u)) : 0 ∉ A :=
  fun h => unit_ne (q.unit _ h) rfl

theorem Pair.orbit_size (q : Pair O A u (-u)) (hx : x ∈ A)
    (he : x ≠ mate (code u) x) : (orbit4 (code u) x).card = 4 := by
  have hn : x ≠ 0 := fun e => q.zero (e ▸ hx)
  have hm : mate (code u) x ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (unit_ne (code_norm (fun e => q.diff (by simp [e]))))) hn
  have hc : mate (code u) x ≠ -x := by
    intro h
    apply q.axis_ne hx
    simpa [pow_two] using (mate_eq hn).mp h
  have hd : x ≠ -mate (code u) x := fun h => hc (neg_eq_iff_eq_neg.mp h.symm)
  have h₁ : x ≠ -x := fun h => hn (neg_eq_self.mp h.symm)
  have h₂ : mate (code u) x ≠ -mate (code u) x := fun h => hm (neg_eq_self.mp h.symm)
  simp [orbit4,he,h₁,h₂,hc,hd]

theorem Pair.orbit_eq (q : Pair O A u (-u)) (he : X ∈ overlap A (code u))
    (hx : x ∈ X) : X = orbit4 (code u) x := by
  obtain ⟨hf,hg⟩ := mem_inter.mp he
  obtain ⟨hs,hc,_⟩ := mem_paired.mp hg
  have hv := (mem_filter.mp hf).2
  obtain ⟨hm,hd⟩ := paired_at q.zero hg hx
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · exact insert_subset hx (insert_subset hm (insert_subset (hv x hx)
      (singleton_subset_iff.mpr (hv _ hm))))
  rw [hc,q.orbit_size (hs hx) hd]

theorem Pair.overlap_disjoint (q : Pair O A u (-u)) :
    (↑(overlap A (code u)) : Set (Finset ℂ)).PairwiseDisjoint id := by
  intro X hx Y hy hn
  exact disjoint_left.mpr fun z h h' => hn ((q.orbit_eq hx h).trans (q.orbit_eq hy h').symm)

end Trace

end Directions
