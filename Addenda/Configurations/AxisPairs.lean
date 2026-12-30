module

public import Addenda.Configurations.AxisEdges

/-!
# The exact count of pairs of parallel chords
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

theorem edge_shape (he : X ∈ edges A p) :
    ∃ a b, X = {a,b} ∧ a*b = -p := by
  obtain ⟨_,hc,hp⟩ := mem_edges.mp he
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  exact ⟨a,b,rfl,by simpa [productOf,hab] using hp⟩

theorem edge_recover (ha : 0 ∉ A) (hs : E ⊆ edges A p) : edges (E.biUnion id) p = E := by
  have hh : E.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨X,hX,hm⟩ := mem_biUnion.mp hx
    exact (mem_edges.mp (hs hX)).1 hm
  ext X
  constructor
  · intro hx
    have he := mem_edges.mp hx
    obtain ⟨x,h⟩ := card_pos.mp (by rw [he.2.1];decide : 0 < X.card)
    obtain ⟨Y,hy,hm⟩ := mem_biUnion.mp (he.1 h)
    have hc := edge_mate ha (mem_edges.mpr ⟨he.1.trans hh,he.2⟩) h
    rwa [hc,←edge_mate ha (hs hy) hm]
  intro hx
  exact mem_edges.mpr ⟨subset_biUnion_of_mem id hx,(mem_edges.mp (hs hx)).2⟩

theorem pair_image (ha : 0 ∉ A) (p : ℂ) :
    (powersetCard 2 (edges A p)).image (fun E => E.biUnion id) = paired A p := by
  ext X
  rw [mem_image,mem_paired]
  constructor
  · rintro ⟨E,hE,rfl⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hE
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨Y,hy,hm⟩ := mem_biUnion.mp hz
      exact (mem_edges.mp (hs hy)).1 hm
    · have hd : (↑E : Set (Finset ℂ)).PairwiseDisjoint id :=
        fun _ hb _ hc => edges_disjoint ha p (hs hb) (hs hc)
      rw [card_biUnion hd,sum_congr rfl (fun X h => show (id X).card = 2 from
        (mem_edges.mp (hs h)).2.1),sum_const,smul_eq_mul,hc]
    obtain ⟨U,V,hUV,rfl⟩ := card_eq_two.mp hc
    obtain ⟨a,b,hu,hab⟩ := edge_shape (hs (mem_insert_self ..))
    obtain ⟨c,d,hv,hcd⟩ := edge_shape (hs (mem_insert_of_mem (mem_singleton_self V)))
    exact ⟨a,b,c,d,by ext; simp [hu,hv];tauto,hab,hcd⟩
  rintro ⟨hs,hc,a,b,c,d,rfl,hab,hcd⟩
  have h₁ : a ≠ b := by
    rintro rfl
    rw [insert_idem] at hc
    have := card_le_three (a := a) (b := c) (c := d)
    omega
  have h₂ : c ≠ d := by
    rintro rfl
    rw [pair_eq_singleton] at hc
    have := card_le_three (a := a) (b := b) (c := c)
    omega
  have h₃ : ({a,b} : Finset ℂ) ≠ {c,d} := by
    intro e
    rw [←e,insert_comm b a,insert_idem,pair_eq_singleton] at hc
    rw [card_pair h₁] at hc;omega
  refine ⟨{{a,b},{c,d}},mem_powersetCard.mpr ⟨?_,card_pair h₃⟩,by ext;simp;tauto⟩
  refine insert_subset (mem_edges.mpr ⟨?_,card_pair h₁,by simp [productOf,h₁,hab]⟩)
    (singleton_subset_iff.mpr (mem_edges.mpr ⟨?_,card_pair h₂,by simp [productOf,h₂,hcd]⟩))
  · exact Subset.trans (by simp) hs
  exact Subset.trans (subset_insert .. |>.trans (subset_insert ..)) hs

theorem paired_card (ha : 0 ∉ A) (p : ℂ) :
    (paired A p).card = (edges A p).card.choose 2 := by
  rw [←pair_image ha,card_image_of_injOn,card_powersetCard]
  intro E hE F hF hh
  exact (edge_recover ha (mem_powersetCard.mp hE).1).symm.trans
    ((congrArg (fun S => edges S p) hh).trans (edge_recover ha (mem_powersetCard.mp hF).1))

end Trace

end Directions
