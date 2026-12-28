module

public import Directions.Occupancy.ConvexTriangle

/-!
# Cyclic order of convex vertices and direction ranks
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

open Grid

variable {S V : Finset ℂ} {a x y z p : ℂ} {i j k : ℕ}

theorem cycle (a b c : ℂ) : turn a b c = turn b c a := by
  simp only [turn,det,sub_re,sub_im]
  ring

theorem swap (a b c : ℂ) : turn a b c = -turn a c b := by
  simp only [turn,det,sub_re,sub_im]
  ring

theorem triangle (hg : General V) (hv : ∀ t ∈ V, Vertex V t)
    (hp : p ∈ V) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (ha : 0 < turn p x y) (hb : 0 < turn p x z) (hc : 0 < turn p y z) :
    0 < turn x y z := by
  have hpx : p ≠ y := by rintro rfl;simp [turn,det] at ha
  have hxy : x ≠ y := by rintro rfl;simp [turn,det,mul_comm] at ha
  have hxz : x ≠ z := by rintro rfl;simp [turn,det,mul_comm] at hb
  have hyz : y ≠ z := by rintro rfl;simp [turn,det,mul_comm] at hc
  by_contra! he
  have hn := lt_of_le_of_ne he (hg.turn_ne hx hy hz hxy hxz hyz)
  apply OpenConics.triangle hp hx hz hpx _ _ ha (hv y hy)
  · rwa [swap x z y,neg_pos]
  rw [cycle z p y]
  exact hc

theorem rank_enum {α : Type} [Inhabited α] [DecidableEq α]
    {T : Finset α} (f : α → ℝ) (hi : Set.InjOn f ↑T) :
    ∃ u : ℕ → α, (∀ i < T.card, u i ∈ T) ∧
      ∀ i j : ℕ, i < j → j < T.card → f (u i) < f (u j) := by
  let X := T.image f
  have hc : X.card = T.card := card_image_of_injOn hi
  have hr : X.image (Grid.rank X) = range X.card := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ hx => mem_range.mpr (Grid.rank_lt hx)
    · rw [card_range, card_image_of_injOn (Grid.rank_inj X)]
  have hex : ∀ i < T.card, ∃ z ∈ T, Grid.rank X (f z) = i := by
    intro i hi
    have hm : i ∈ X.image (Grid.rank X) := by rw [hr, mem_range];omega
    obtain ⟨_,ha,he⟩ := mem_image.mp hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact ⟨z,hz,he⟩
  choose! g hg he using hex
  refine ⟨g,hg,?_⟩
  intro i j hij hj
  by_contra! h
  have := Grid.rank_mono X h
  rw [he j hj,he i (hij.trans hj)] at this
  omega

structure Polygon (S : Finset ℂ) where
  gen : General S
  sep : Set.InjOn Complex.re ↑S
  v : ℕ → ℂ
  mem : ∀ i < S.card, v i ∈ S
  inject : Set.InjOn v ↑(range S.card)
  oriented : ∀ i j k : ℕ, i < j → j < k → k < S.card → 0 < turn (v i) (v j) (v k)

theorem polygon (hg : General V) (hv : ∀ t ∈ V, Vertex V t)
    (hsep : Set.InjOn Complex.re ↑V) (hn : 0 < V.card) :
    ∃ S ⊆ V, S.card + 1 = V.card ∧ Nonempty (Polygon S) := by
  obtain ⟨a,ha,hmin⟩ := V.exists_min_image Complex.re (card_pos.mp hn)
  let S := V.erase a
  have hs : S ⊆ V := erase_subset ..
  have hlt (x) (hx : x ∈ S) : a.re < x.re :=
    lt_of_le_of_ne (hmin x (hs hx)) (fun e => (mem_erase.mp hx).1 (hsep (hs hx) ha e.symm))
  have hinj : Set.InjOn (slope a) ↑S := by
    intro x hx y hy he
    by_contra hn
    exact hg.turn_ne ha (hs hx) (hs hy) (mem_erase.mp hx).1.symm (mem_erase.mp hy).1.symm hn
      (det_of_slope_eq (hlt _ hx) (hlt _ hy) he)
  obtain ⟨v,hm,ho⟩ := rank_enum (slope a) hinj
  have hi : Set.InjOn v ↑(range S.card) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((ho i j h (mem_range.mp hj)).ne (congrArg (slope a) he)).elim
    · exact h
    exact ((ho j i h (mem_range.mp hi)).ne (congrArg (slope a) he.symm)).elim
  have ht {i j} (h : i < j) (hj : j < S.card) : 0 < turn a (v i) (v j) := by
    have hx := hm i (h.trans hj)
    have hy := hm j hj
    apply lt_of_le_of_ne ((slope_turn (hlt _ hx) (hlt _ hy)).mp (ho _ _ h hj).le)
    exact (hg.turn_ne ha (hs hx) (hs hy) (mem_erase.mp hx).1.symm
      (mem_erase.mp hy).1.symm (fun he => h.ne (hi (mem_range.mpr (h.trans hj))
        (mem_range.mpr hj) he))).symm
  refine ⟨S,hs,by unfold S;rw [card_erase_of_mem ha];omega,
    ⟨hg.mono hs,hsep.mono (coe_subset.mpr hs),v,hm,hi,?_⟩⟩
  intro i j k hij hjk hk
  exact triangle hg hv ha (hs (hm _ (by omega))) (hs (hm _ (by omega))) (hs (hm _ hk))
    (ht hij (hjk.trans hk)) (ht (hij.trans hjk) hk) (ht hjk hk)

namespace Polygon

variable (a : Polygon S)

theorem all : (range S.card).image a.v = S := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i hi => a.mem i (mem_range.mp hi))
  rw [card_image_of_injOn a.inject,card_range]

theorem ne (hij : i < j) (hj : j < S.card) : a.v i ≠ a.v j :=
  fun he => hij.ne (a.inject (mem_range.mpr (hij.trans hj)) (mem_range.mpr hj) he)

end Polygon

end Corners

end Directions
