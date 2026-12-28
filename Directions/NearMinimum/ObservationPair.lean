module

public import Directions.NearMinimum.ObservationSides

/-!
# Two different side triples constrain all the matching observers to a conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}

theorem matches_conic (hp : General P) (ha : a.Proper P) (hb : b.Proper P)
    (hd : sides a ≠ sides b)
    (hm : ∀ x ∈ X, ∃ y, Matches a.a a.b a.c b.a b.b b.c x y) :
    OnConic (a.pts ∪ X) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha
  obtain ⟨_,_,_,h₇,h₈,h₉⟩ := hb
  have ht := hp.turn_ne h₁ h₂ h₃ h₄ h₅ h₆
  by_cases hv : det (a.b-a.a) (b.b-b.a) = 0
  · by_cases hw : det (a.c-a.b) (b.c-b.b) = 0
    · have hh : det (a.a-a.c) (b.a-b.c) ≠ 0 := fun h => hd (Prod.ext
        ((det_iff_ray h₄.symm h₇.symm).mp hv) (Prod.ext ((det_iff_ray h₆.symm h₉.symm).mp hw)
          ((det_iff_ray h₅ h₈).mp h)))
      rw [show a.pts ∪ X = insert a.c (insert a.a (insert a.b X)) by
        ext; simp only [Tri.pts,mem_union,mem_insert,mem_singleton];tauto]
      apply through_three (by rw [cycle a.c];exact ht) hh
      intro x hx
      obtain ⟨y,u,v,w⟩ := hm x hx
      exact ⟨y,w,u,v⟩
    rw [show a.pts ∪ X = insert a.b (insert a.c (insert a.a X)) by
      ext; simp only [Tri.pts,mem_union,mem_insert,mem_singleton];tauto]
    apply through_three (by rw [←cycle a.a];exact ht) hw
    intro x hx
    obtain ⟨y,u,v,w⟩ := hm x hx
    exact ⟨y,v,w,u⟩
  rw [show a.pts ∪ X = insert a.a (insert a.b (insert a.c X)) by
    ext; simp only [Tri.pts,mem_union,mem_insert,mem_singleton];tauto]
  exact through_three ht hv hm

def Sparse (P : Finset ℂ) (c : ℕ) := ∀ X ⊆ P, OnConic X → X.card ≤ c+3

theorem pair_bound (hp : General P) (ha : a.Proper P) (hb : b.Proper P)
    (hd : sides a ≠ sides b) (hc : Sparse P c)
    (hx : X ⊆ P) (hy : Y ⊆ P) (hx' : ∀ x ∈ X, x ∉ a.pts) (hy' : ∀ y ∈ Y, y ∉ b.pts) :
    ((X ×ˢ Y).filter fun u => a.rays u.1 = b.rays u.2).card ≤ c := by
  let D := X.filter fun x => ∃ y ∈ Y, a.rays x = b.rays y
  have hq : OnConic (a.pts ∪ D) := by
    apply matches_conic hp ha hb hd
    intro x hh
    obtain ⟨h₁,y,h₂,he⟩ := mem_filter.mp hh
    exact ⟨y,matched (hx' _ h₁) (hy' _ h₂) he⟩
  have h : Disjoint a.pts D := disjoint_left.mpr fun _ h₁ h₂ => hx' _ (mem_filter.mp h₂).1 h₁
  have hh := hc _ (union_subset (Tri.mem ha) ((filter_subset ..).trans hx)) hq
  rw [card_union_of_disjoint h,Tri.card ha] at hh
  refine le_trans ?_ (show D.card ≤ c by omega)
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨he,he'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_product.mp he).1,_,(mem_product.mp he).2,he'⟩
  rintro ⟨x,p⟩ he ⟨y,q⟩ hf hxy
  change x=y at hxy
  subst y
  obtain ⟨he,he'⟩ := mem_filter.mp he
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  have h₁ := (mem_product.mp he).2
  have h₂ := (mem_product.mp hf).2
  exact Prod.ext rfl (rays_inj hp hb (hy h₁) (hy h₂) (hy' _ h₁) (hy' _ h₂)
    (he'.symm.trans hf'))

end Observers

end Directions
