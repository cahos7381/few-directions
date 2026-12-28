module

public import Directions.NearMinimum.MovingFan

/-!
# A continuum of configurations with 2n−3 directions

Keep all a vertices of a regular polygon. The new point moves along
one tangent. Exactly one old vertex becomes interior and there is
exactly one repeated direction in the fan at the new point.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Chord Apex Cardinal

variable {a n : ℕ} {s : ℝ}

theorem edge_mem (ha : 4 ≤ a) : edge a ∈ roots a :=
  (mem_roots (by omega : 0 < a)).mpr (edge_root (by omega)).pow_eq_one

theorem pole_class (ha : 4 ≤ a) (hs : s ∈ window (edge a).re)
    (hu : ∀ x ∈ roots a, x ≠ edge a → fan (pole (edge a) s) x ∉ codes (roots a)) :
    affineClass (insert (pole (edge a) s) (roots a)) ∈ shapes (a+1) (2*a-1) := by
  let t := edge a
  let p := pole t s
  let P := insert p (roots a)
  have hz : 0 < a := by omega
  have ht : t ∈ roots a := edge_mem ha
  have hc : conj t ∈ roots a := by
    rw [mem_roots hz,← map_pow,(mem_roots hz).mp ht,map_one]
  obtain ⟨h0,h1⟩ := bounds ha
  have hp : 1 < ‖p‖ := pole_outside h0 h1 hs
  have ht' := roots_unit hz ht
  obtain ⟨hg,hm⟩ := tangent_count ha ht hp.ne' ((pole_touch ht' s).fan_eq ht' hp.ne') hu
  have hn : p ∉ roots a := fun hx => hp.ne' (roots_unit hz hx)
  have hs' : P.card = a+1 := by rw [show P = insert p (roots a) from rfl,card_insert_of_notMem hn,card_roots hz]
  have hv : (1 : ℂ) ∈ P := mem_insert_of_mem (one_mem_roots hz)
  have hi : ¬Vertex P 1 := hidden h0 h1 hs (mem_insert_self ..)
    (mem_insert_of_mem ht) (mem_insert_of_mem hc)
  refine ⟨P,1,hs',hg,(single_iff_unique hg).mpr ⟨hv,?_,?_⟩,hm,rfl⟩
  · by_contra h
    exact hi (hg.vertex_of_not_interior hv h (hg.hull_interior (by change 3 ≤ P.card;omega)))
  intro x hx hxi
  by_contra hne
  apply Set.disjoint_left.mp (disjoint_interior_extremePoints _) hxi
  rcases mem_insert.mp hx with hh|hh
  · rw [hh]
    refine furthest hg (mem_insert_self ..) (norm_pos_iff.mp (zero_lt_one.trans hp)) ?_
    intro y hy
    rcases mem_insert.mp hy with hy|hy
    · rw [hy]
    rw [roots_unit hz hy]
    exact hp.le
  have hx' := roots_unit hz hh
  refine vertex_axis hg (mem_insert_of_mem hh) (unit_ne hx') ?_
  intro y hy
  rw [unit_conj hx',one_re,proj_swap]
  rcases mem_insert.mp hy with hy|hy
  · rw [hy]
    exact pole_support hx' ht' h0 hs (by rw [edge_re];exact max_re (by omega) hh hne)
  have := (abs_le.mp (projection_le hx' (conj y))).2
  rwa [norm_conj,roots_unit hz hy] at this

theorem many_three_aux (ha : 4 ≤ a) : Cardinal.mk (shapes (a+1) (2*a-1)) = 𝔠 := by
  have hz : 0 < a := by omega
  have ht := edge_mem ha
  obtain ⟨h0,h1⟩ := bounds ha
  have hu : Phase.UnitSet (roots a) := fun _ hx => roots_unit hz hx
  have hf := pole_inj h0 h1
  have he (s) (hs : s ∈ window (edge a).re) : ‖pole (edge a) s‖ ≠ 1 := (pole_outside h0 h1 hs).ne'
  have hv (s) (hs : s ∈ window (edge a).re) :
      fan (pole (edge a) s) (edge a) = -(edge a*edge a) :=
    (pole_touch (hu _ ht) s).fan_eq (hu _ ht) (he s hs)
  obtain ⟨U,hU,hc,hf'⟩ := avoid hu ht hf.injOn he hv (Set.Ioo_infinite (window_lt h0))
  have hspan := hu.general.hull_interior (by rw [card_roots hz];omega)
  rw [window,mk_Ioo_real (window_lt h0)] at hc
  exact continuum_of_family (interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hspan)
    hc hf.injOn (fun _ hs h => he _ (hU hs) (hu _ h))
    (fun _ hs => pole_class ha (hU hs) (hf' _ hs))

theorem many_three (hn : 5 ≤ n) : Cardinal.mk (shapes n (2*n-3)) = 𝔠 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [show 2*(a+1)-3 = 2*a-1 by omega]
  exact many_three_aux (by omega)

end Moving

end Directions
