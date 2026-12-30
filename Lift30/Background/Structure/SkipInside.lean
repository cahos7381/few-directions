module

public import Lift30.Background.Structure.SkipCut

/-!
# The exact number of interior points for nearby poles on a fixed secant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Skip

open Chord Filter Topology

variable {n j : ℕ} {q z : ℂ}

structure Position (n j : ℕ) (q : ℂ) : Prop where
  outside : 1 < ‖q‖
  clear : Moving.Clear (roots n) (tip n j) q
  inside : ∀ z ∈ Moving.cap (roots n) (tip n j), Inside (centre n j) q z

theorem Window.here (a : Window n j) : Position n j (pole n j) :=
  ⟨a.outside,a.clear,fun _ hz => a.inside hz⟩

theorem Window.near (a : Window n j) :
    ∀ᶠ r : ℝ in 𝓝 0, 0 < r → Position n j (Moving.closer (pole n j) (left n j) r) := by
  let f := Moving.closer (pole n j) (left n j)
  have hc : Continuous f := by unfold f Moving.closer;fun_prop
  have hf : f 0 = pole n j := by simp [f,Moving.closer]
  have hp : ∀ᶠ r in 𝓝 (0:ℝ), 1 < ‖f r‖ :=
    hc.norm.continuousAt.eventually (lt_mem_nhds (by simpa [hf] using a.outside))
  have hi : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ∈ Moving.cap (roots n) (tip n j), Inside (centre n j) (f r) z := by
    apply (finite_toSet _).eventually_all.mpr
    intro z hz
    exact (hc.continuousAt (x := 0)).eventually (by rw [hf];exact (a.inside hz).open_pole)
  refine ((hp.and hi).and (gt_mem_nhds zero_lt_one)).mono ?_
  rintro r ⟨⟨hp,hi⟩,hr⟩ h
  refine ⟨hp,?_,hi⟩
  intro z hz
  have hu := Moving.dot_le (roots_unit a.pos (mem_sdiff.mp hz).1) (roots_unit a.pos a.hL)
  rw [Moving.closer_proj]
  nlinarith [a.clear z hz]

namespace Position

theorem nz (b : Position n j q) : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans b.outside)

theorem size (b : Position n j q) (a : Window n j) : (figure n j q).card = n :=
  (Trim.size (a.retained.unit a.pos) b.nz b.outside.ne').trans a.count

theorem between (b : Position n j q) (a : Window n j) (hz : z ∈ Trim.arcs n (tip n j)) :
    ¬Vertex (figure n j q) z := by
  have ht : (1:ℂ) ∈ Trim.ends 1 (centre n j) := Trim.mem_both.mpr (Or.inl (by simp))
  have hu : centre n j ∈ Trim.ends 1 (centre n j) := Trim.mem_both.mpr (Or.inl (by simp))
  have hn (x) (hx : x ∈ Moving.cap (roots n) (tip n j)) : x ≠ 1 := by
    rintro rfl
    exact (Moving.mem_cap.mp hx).2.ne ((contact norm_one).mp a.short.first).symm
  have hs : Trim.ends 1 (centre n j) ⊆ figure n j q := a.kept.trans (Trim.sub ..)
  rcases Trim.mem_both.mp hz with h|h
  · obtain ⟨h₁,h₂,h₃⟩ := b.inside z h
    exact OpenConics.triangle (hs ht) (Trim.plus ..) (hs hu) (hn _ h).symm h₁ h₂ h₃
  have hv := (b.inside _ h).neg (hs ((Trim.symmetric ..).mpr ht))
    (hs ((Trim.symmetric ..).mpr hu)) (Trim.minus ..) (hn _ h)
  rwa [neg_neg] at hv

theorem count (b : Position n j q) (a : Window n j) (hg : General (figure n j q)) :
    (innerPoints (figure n j q)).card = 2*j-1 := by
  have hs : (interior (convexHull ℝ (↑(figure n j q) : Set ℂ))).Nonempty :=
    hg.hull_interior (by rw [b.size a];have := a.size;omega)
  have he : innerPoints (figure n j q) = polygon n j ∩ Trim.arcs n (tip n j) := by
    apply Subset.antisymm
    · intro x hx
      have hm := Hidden.inner_sub (show Solo.External n q from ⟨a.pos,b.outside⟩)
        hg (Trim.parent q a.layer.sub) hx
      have hv : x ∈ Moving.cap (roots n) (tip n j) ∪ Moving.cap (roots n) (-(tip n j)) := by
        rcases mem_union.mp hm with h|h
        · exact mem_union_left _ (by
            by_contra hn
            exact (Twin.mem_arc.mp h).2.not_ge (b.clear _ (mem_sdiff.mpr ⟨(Twin.mem_arc.mp h).1,hn⟩)))
        apply mem_union_right
        by_contra hn
        exact (Twin.mem_arc.mp h).2.not_ge (Moving.clear_neg a.pos a.even b.clear _
          (mem_sdiff.mpr ⟨(Twin.mem_arc.mp h).1,hn⟩))
      have hu := roots_unit a.pos ((mem_union.mp hm).elim
        (fun h => (Twin.mem_arc.mp h).1) (fun h => (Twin.mem_arc.mp h).1))
      refine mem_inter.mpr ⟨?_,by rwa [Trim.arcs_eq a.pos a.even]⟩
      rcases Trim.mem.mp (mem_inner.mp hx).1 with rfl|rfl|h
      · rw [norm_neg] at hu;exact (b.outside.ne' hu).elim
      · exact (b.outside.ne' hu).elim
      exact h
    intro x hx
    obtain ⟨hp,ht⟩ := mem_inter.mp hx
    have hm : x ∈ figure n j q := Trim.sub _ _ hp
    exact mem_inner.mpr ⟨hm,by_contra fun h => b.between a ht (hg.vertex_of_not_interior hm h hs)⟩
  rw [he,a.retained.count]

end Position

end Skip

end Directions
