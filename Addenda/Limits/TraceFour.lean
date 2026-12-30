module

public import Addenda.Limits.TraceMatches

/-!
# Four-sets completed to a conic by two fixed points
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

abbrev Packed := (s : ℂ × ℂ) × (fun _ : ℂ × ℂ => ℂ × ℂ) s

def orders (X : Finset ℂ) : Finset Packed :=
  X.offDiag.sigma (α := fun _ => ℂ × ℂ) fun s => ((X.erase s.1).erase s.2).offDiag

def quadruples (A : Finset ℂ) (u v : ℂ) : Finset (Finset ℂ) :=
  (powersetCard 4 A).filter fun X => OnConic (insert v (insert u X))

theorem orders_card (hx : X.card = 4) : (orders X).card = 24 := by
  have h (s) (hs : s ∈ X.offDiag) : ((X.erase s.1).erase s.2).offDiag.card = 2 := by
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hs
    rw [offDiag_card,card_erase_of_mem (mem_erase.mpr ⟨hn.symm,hb⟩),
      card_erase_of_mem ha,hx]
  rw [orders,card_sigma,sum_congr rfl h,sum_const,smul_eq_mul,offDiag_card,hx]

theorem parts {r : Packed} (hx : X.card = 4) (h : r ∈ orders X) :
    r.1 ∈ X.offDiag ∧ r.2 ∈ X.offDiag ∧ X = {r.1.1,r.1.2,r.2.1,r.2.2} := by
  obtain ⟨hs,ht⟩ := mem_sigma.mp h
  obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hs
  obtain ⟨hc,hd,hcd⟩ := mem_offDiag.mp ht
  obtain ⟨hcb,hc⟩ := mem_erase.mp hc
  obtain ⟨hdb,hd⟩ := mem_erase.mp hd
  obtain ⟨hca,hc⟩ := mem_erase.mp hc
  obtain ⟨hda,hd⟩ := mem_erase.mp hd
  refine ⟨hs,mem_offDiag.mpr ⟨hc,hd,hcd⟩,Eq.symm ?_⟩
  apply eq_of_subset_of_card_le
    (insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd))))
  rw [hx,(card_eq_four.mpr ⟨_,_,_,_,hab,hca.symm,hda.symm,hcb.symm,hdb.symm,hcd,rfl⟩)]

theorem pack_count (A : Finset ℂ) (u v : ℂ) :
    ((quadruples A u v).biUnion orders).card = 24*(quadruples A u v).card := by
  have hc (X) (hx : X ∈ quadruples A u v) := (mem_powersetCard.mp (mem_filter.mp hx).1).2
  have hd : (↑(quadruples A u v) : Set (Finset ℂ)).PairwiseDisjoint orders := by
    intro X hX Y hY hn
    apply disjoint_left.mpr
    intro r hx hy
    exact hn ((parts (hc X hX) hx).2.2.trans (parts (hc Y hY) hy).2.2.symm)
  rw [card_biUnion hd,sum_congr rfl (fun X hx => orders_card (hc X hx)),
    sum_const,smul_eq_mul,mul_comm]

theorem Pair.quads (p : Pair O A u v) (hh : 0 < h) (ha : A ⊆ roots h) :
    6*(quadruples A u v).card ≤ 5*A.card^2 := by
  have hs : (quadruples A u v).biUnion orders ⊆ pairs A u v := by
    intro r hr
    obtain ⟨X,hX,hr⟩ := mem_biUnion.mp hr
    obtain ⟨hx,he⟩ := mem_filter.mp hX
    obtain ⟨hx,h₄⟩ := mem_powersetCard.mp hx
    have hm : X.offDiag ⊆ A.offDiag := by
      intro s hs
      obtain ⟨ha,hb,hc⟩ := mem_offDiag.mp hs
      exact mem_offDiag.mpr ⟨hx ha,hx hb,hc⟩
    obtain ⟨hs,ht,hX⟩ := parts h₄ hr
    refine mem_sigma.mpr ⟨hm hs,mem_filter.mpr ⟨hm ht,?_⟩⟩
    apply (eq_div_iff (p.pos (hm hs))).mpr
    rw [mul_comm]
    exact p.condition (hm hs) (hm ht) hX h₄ he
  have hu := (card_le_card hs).trans (p.pairs_card hh ha)
  rw [pack_count] at hu
  omega

end Trace

end Directions
