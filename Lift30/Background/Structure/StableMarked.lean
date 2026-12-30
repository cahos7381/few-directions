module

public import Lift30.Background.Structure.StableBuild

/-!
# Three sharp model families for prescribed circular vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Trim

variable {A P : Finset ℂ} {t h k : ℕ}

theorem Grown.count (g : Grown P A k) (hh : 0 < h) (ha : OneLayer A h) :
    (codes P).card = h+k*A.card+k*imbalance A+k^2 := by
  have hs : A.card ≤ (both A).card := card_le_card subset_union_left
  have hb : (both A).card = A.card+imbalance A := (Nat.add_sub_of_le hs).symm
  rw [g.dirs,ha.card hh,hb]
  ring

theorem Grown.nozero (g : Grown P A k) : 0 ∉ P := fun h => g.nz (mem_union_left _ h)

theorem Grown.general (g : Grown P A k) : General P :=
  g.gen.mono (show P ⊆ both P from subset_union_left)

theorem Grown.exact (g : Grown P A k) (hh : 0 < h) (ha : OneLayer A h)
    (ht : 3 ≤ t) (hr : roots t ⊆ A) (hl : 2*k+5 ≤ A.card) :
    Exact P A (A.card+2*k) (2*k) (h+k*A.card+k*imbalance A+k^2) :=
  exact_of_polygon g.sub g.general g.size (by rw [card_lines,g.count hh ha])
    rfl hl ht hr (fun _ hx => roots_unit hh (ha.sub hx)) g.disk

theorem Grown.marked (g : Grown P A k) (hh : 0 < h) (he : Even h) (ha : OneLayer A h)
    (ht : 3 ≤ t) (hr : roots t ⊆ A) (hl : 2*k+6 ≤ A.card) :
    Marked (insert 0 P) A (A.card+2*k+1) (2*k+1) (h+k*A.card+k*imbalance A+k^2) := by
  refine marked_of_polygon (g.sub.trans (subset_insert ..)) (by
    rw [card_insert_of_notMem g.nozero,g.size]) (by rw [card_lines,g.center hh he ha,g.count hh ha])
    (by omega) (by omega) ht hr (fun _ hx => roots_unit hh (ha.sub hx)) ?_
  intro x hx hn
  rcases mem_insert.mp hx with rfl|hx
  · norm_num
  exact g.disk _ hx hn

theorem Grown.missing (g : Grown P A k) (hh : 0 < h) (he : Even h) (ha : OneLayer A h)
    (ht : 3 ≤ t) (hr : roots t ⊆ A) (hl : 2*k+7 ≤ A.card) :
    ∃ p, Marked (insert p (insert 0 P)) A (A.card+2*(k+1)) (2*(k+1))
      (h+(k+1)*A.card+k*imbalance A+(k+1)^2) := by
  obtain ⟨p,hp,hp',hm⟩ := g.apex hh he ha
  refine ⟨p,marked_of_polygon (g.sub.trans ((subset_insert ..).trans (subset_insert ..)))
    (by rw [card_insert_of_notMem hp',card_insert_of_notMem g.nozero,g.size];omega)
    (by rwa [card_lines]) rfl (by omega) ht hr (fun _ hx => roots_unit hh (ha.sub hx)) ?_⟩
  intro x hx hn
  simp only [mem_insert] at hx
  rcases hx with rfl|rfl|hx
  · exact hp
  · norm_num
  exact g.disk _ hx hn

end LinearBound

end Directions
