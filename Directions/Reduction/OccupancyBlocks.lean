module

public import Directions.Reduction.OccupancyBundles

/-!
# Separated blocks at sites in general position
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

variable {C : ℂ → Finset ℂ}

/-- Distinct directions between sites induce disjoint families of crossing directions. -/
def apart (V : Finset ℂ) (C : ℂ → Finset ℂ) :=
  ∀ x∈V, ∀ y∈V, x ≠ y → ∀ a∈V, ∀ b∈V, a ≠ b → code (x-y) ≠ code (a-b) →
    Disjoint (Third.crossCodes (C x) (C y)) (Third.crossCodes (C a) (C b))

def spanCodes (P V : Finset ℂ) (C : ℂ → Finset ℂ) (d : ℂ) :=
  (codes P).filter fun e =>
    ∃ x∈V, ∃ y∈V, x ≠ y ∧ code (x-y) = d ∧ e ∈ Third.crossCodes (C x) (C y)

theorem span_disjoint (P : Finset ℂ) (h : apart V C) :
    (↑(codes V) : Set ℂ).PairwiseDisjoint (spanCodes P V C) := by
  intro d _ e _ hne
  refine disjoint_left.mpr (fun q hq hq' => ?_)
  obtain ⟨_,x,hx,y,hy,hxy,rfl,h₁⟩ := mem_filter.mp hq
  obtain ⟨_,a,ha,b,hb,hab,rfl,h₂⟩ := mem_filter.mp hq'
  exact disjoint_left.mp (h x hx y hy hxy a ha b hb hab hne) h₁ h₂

theorem pair_sites (hg : General V) (hd : d ∈ codes V) (hs : S ⊆ V) (hn : 2 ≤ S.card)
    (ht : ∀ x∈S, ∀ y∈S, det (axis d) x = det (axis d) y) :
    ∃ x∈V, ∃ y∈V, x ≠ y ∧ S = {x,y} ∧ code (x-y) = d := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  obtain ⟨hu,he⟩ := axis_spec hd
  have h₁ := (collide hu hxy (ht x hx y hy)).trans he
  refine ⟨x,hs hx,y,hs hy,hxy,?_,h₁⟩
  refine Subset.antisymm ?_ (insert_subset hx (singleton_subset_iff.mpr hy))
  intro a ha
  by_contra h
  simp only [mem_insert,mem_singleton,not_or] at h
  have h₂ := (collide hu h.2 (ht a ha y hy)).trans he
  exact hg y (hs hy) x (hs hx) a (hs ha) hxy.symm (Ne.symm h.2) (Ne.symm h.1)
    ((collinear_iff_code hxy.symm (Ne.symm h.2)).mpr (h₁.trans h₂.symm))

theorem block_bound (hg : General P) (hv : General V) (hn : 3 ≤ V.card)
    (hs : ∀ x∈V, C x ⊆ P) (hc : ∀ x∈V, (C x).Nonempty)
    (hd : ∀ x∈V, ∀ y∈V, x ≠ y →
      Disjoint (convexHull ℝ (C x : Set ℂ)) (convexHull ℝ (C y : Set ℂ)))
    (ha : apart V C) :
    2*(∑ x∈V, (C x).card) ≤ (lines P).card + (lines V).card := by
  refine clusters_general hg hv hn ?_ (span_disjoint P ha) (fun _ _ => filter_subset ..)
  intro d hd' S h₁ h₂ h₃
  obtain ⟨x,hx,y,hy,hxy,rfl,rfl⟩ := pair_sites hv hd' h₁ h₂ h₃
  refine ⟨C x,hs x hx,C y,hs y hy,hc x hx,hc y hy,hd x hx y hy hxy,?_,?_⟩
  · rw [sum_pair hxy]
  intro e he
  refine mem_filter.mpr ⟨?_,x,hx,y,hy,hxy,rfl,he⟩
  obtain ⟨p,hp,q,hq,hpq,rfl⟩ := Third.mem_cross.mp he
  exact code_sub_mem (hs _ hx hp) (hs _ hy hq) hpq

end Occupancy
end Directions
