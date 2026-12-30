module

public import Addenda.Configurations.AxisResidual

/-!
# Matching of chords in a prescribed direction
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

def mate (p x : ℂ) := -p/x

def edges (A : Finset ℂ) (p : ℂ) :=
  (powersetCard 2 A).filter fun B => productOf B = -p

def paired (A : Finset ℂ) (p : ℂ) :=
  (powersetCard 4 A).filter fun B => parallel B p

theorem mate_eq (hx : x ≠ 0) : mate p x = y ↔ x*y = -p := by
  rw [mate,div_eq_iff hx,mul_comm,eq_comm]

theorem mate_neg (p x : ℂ) : mate p (-x) = -mate p x := by rw [mate,mate,div_neg]

theorem mem_edges : X ∈ edges A p ↔ X ⊆ A ∧ X.card = 2 ∧ productOf X = -p := by
  simp [edges,and_assoc]

theorem mem_paired : X ∈ paired A p ↔ X ⊆ A ∧ X.card = 4 ∧ parallel X p := by
  simp [paired,and_assoc]

theorem edge_mate (ha : 0 ∉ A) (he : X ∈ edges A p) (hx : x ∈ X) :
    X = {x,mate p x} := by
  obtain ⟨hs,hc,hp⟩ := mem_edges.mp he
  have hn : x ≠ 0 := fun e => ha (e ▸ hs hx)
  have h : (X.erase x).card = 1 := by rw [card_erase_of_mem hx,hc]
  obtain ⟨y,hy⟩ := card_eq_one.mp h
  rw [productOf,←mul_prod_erase _ _ hx,hy,prod_singleton] at hp
  rw [(mate_eq hn).mpr hp,←hy,insert_erase hx]

theorem edges_disjoint (ha : 0 ∉ A) (p : ℂ) :
    (↑(edges A p) : Set (Finset ℂ)).PairwiseDisjoint id := by
  intro X hx Y hy hn
  exact disjoint_left.mpr fun z h h' => hn ((edge_mate ha hx h).trans (edge_mate ha hy h').symm)

theorem make_edge (ha : 0 ∉ A) (hx : x ∈ A) (hy : mate p x ∈ A) (he : x ≠ mate p x) :
    {x,mate p x} ∈ edges A p := by
  refine mem_edges.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_pair he,?_⟩
  rw [productOf,prod_insert (by simpa using he),prod_singleton]
  exact (mate_eq (show x ≠ 0 from fun e => ha (e ▸ hx))).mp rfl

theorem edge_union (ha : 0 ∉ A) (p : ℂ) :
    (edges A p).biUnion id = A.filter fun x => mate p x ∈ A ∧ x ≠ mate p x := by
  ext x
  rw [mem_biUnion,mem_filter]
  constructor
  · rintro ⟨X,hx,h⟩
    obtain ⟨hs,hc,_⟩ := mem_edges.mp hx
    rw [edge_mate ha hx h] at hs hc
    exact ⟨hs (by simp),hs (by simp),fun e => by rw [←e,pair_eq_singleton,card_singleton] at hc;omega⟩
  rintro ⟨hx,hy,he⟩
  exact ⟨_,make_edge ha hx hy he,mem_insert_self ..⟩

theorem edge_count (ha : 0 ∉ A) (p : ℂ) :
    2*(edges A p).card = (A.filter fun x => mate p x ∈ A ∧ x ≠ mate p x).card := by
  rw [←edge_union ha,card_biUnion (edges_disjoint ha p),sum_congr rfl
    (fun X h => show (id X).card = 2 from (mem_edges.mp h).2.1),sum_const,smul_eq_mul,mul_comm]

theorem edge_cap (ha : 0 ∉ A) (p : ℂ) : 2*(edges A p).card ≤ A.card := by
  rw [edge_count ha];exact card_filter_le ..

end Trace

end Directions
