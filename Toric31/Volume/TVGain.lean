/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVSimplex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

variable {d n m k : ℕ} {B : Finset (Grid d)}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A S T : Finset V} {x y v : V} {f h : V →ₗ[ℚ] ℚ}

theorem nonneg (hf : ∀ y∈S,0≤f y) (hx : x∈n • S) : 0≤f x := by
  induction n generalizing x with
  | zero =>
    rw [zero_smul,Finset.mem_zero] at hx
    rw [hx,map_zero]
  | succ n ih =>
    rw [succ_nsmul] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    rw [map_add]
    exact add_nonneg (ih ha) (hf _ hb)

theorem gain [Module.Finite ℚ V] (hd : finrank ℚ V = d+1)
    (hs : finrank ℚ V < S.card) (hh : ∀ x∈S,h x=1)
    (ht : Submodule.span ℚ (S : Set V)=⊤) (n : ℕ) :
    ∃ v∈S, Submodule.span ℚ (↑(S.erase v) : Set V)=⊤ ∧
      ((n+1) • S.erase v).card + (n+d).choose d ≤ ((n+1) • S).card := by
  obtain ⟨v,hv,hA,g,hgv,hg⟩ := extreme hs hh ht
  obtain ⟨p,hp,hp',hT⟩ := cut hA hgv hg
  let A := S.erase v
  let T := insert v (contacts A p)
  have hTS : T ⊆ S := insert_subset hv ((filter_subset _ _).trans (erase_subset _ _))
  have h0 (x : V) (hx : x∈T) : 0 ≤ p x := by
    rcases mem_insert.mp hx with rfl|hx
    · exact hp.le
    exact (mem_filter.mp hx).2.ge
  have h1 (x : V) (hx : x∈A) : 0 ≤ (-p) x := neg_nonneg.mpr (hp' _ hx)
  have hdis : Disjoint ((n+1) • A) (n • T + {v}) := by
    apply disjoint_left.mpr
    intro z hza hzt
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hzt
    have hn : 0 ≤ (-p) (x+y) := nonneg h1 hza
    rw [LinearMap.neg_apply,mem_singleton.mp hy,map_add] at hn
    exact (add_pos_of_nonneg_of_pos (nonneg h0 hx) hp).not_ge (neg_nonneg.mp hn)
  have hb : (n+1) • A ∪ (n • T + {v}) ⊆ (n+1) • S := by
    apply union_subset (nsmul_subset_nsmul_left (erase_subset _ _))
    rw [succ_nsmul]
    exact add_subset_add (nsmul_subset_nsmul_left hTS) (singleton_subset_iff.mpr hv)
  have hcount := card_le_card hb
  rw [card_union_of_disjoint hdis,card_add_singleton] at hcount
  exact ⟨v,hv,hA,(Nat.add_le_add_left (simplex hd hT n) _).trans hcount⟩

end Toric.Volume

end ComplexGap


end Directions.Critical
