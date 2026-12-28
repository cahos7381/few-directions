module

public import Directions.Classification.Escape28Strips

/-!
# Choosing a separated set of representatives in each strip
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P T A X F : Finset ℂ} {q t B : ℝ} {a L U : ℕ} {p x y d u : ℂ} {i : ℤ}

def stable (P : Finset ℂ) (q t : ℝ) (L : ℕ) := weak P t L \ unstable P L q t

theorem stable_sub (P : Finset ℂ) (q t : ℝ) (L : ℕ) : stable P q t L ⊆ P :=
  sdiff_subset.trans (filter_subset _ _)

theorem stable_local (hx : x ∈ stable P q t L) : (node P q x).card ≤ L := by
  obtain ⟨hx,he⟩ := mem_sdiff.mp hx
  obtain ⟨hp,hc⟩ := mem_filter.mp hx
  have hh : node P (t^2) x = node P q x :=
    of_not_not fun h => he (mem_filter.mpr ⟨hp,hc,h⟩)
  rwa [← hh]

structure Representatives (A X F : Finset ℂ) (q : ℝ) (L : ℕ) : Prop where
  sub : F ⊆ X
  sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → q < ‖y-x‖
  enough : (A ∩ X).card ≤ L*F.card

theorem choose_reps (P X : Finset ℂ) (hq : 0 < q) (t : ℝ) (L : ℕ) :
    ∃ F, Representatives (stable P q t L) X F q L := by
  let S := stable P q t L ∩ X
  obtain ⟨F,hF,hs,hc⟩ := net S (by positivity : 0 ≤ q/2)
  have hsub : S ⊆ F.biUnion (node P q) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hc _ hx
    exact mem_biUnion.mpr ⟨y,hy,mem_node.mpr
      ⟨stable_sub _ _ _ _ (mem_inter.mp hx).1,by linarith⟩⟩
  refine ⟨F,hF.trans inter_subset_right,?_,?_⟩
  · intro x hx y hy hne
    have he : 2*(q/2) < dist x y := hs hx hy hne
    rw [dist_comm,dist_eq_norm] at he
    linarith
  · apply (card_le_card hsub).trans
    apply card_biUnion_le.trans
    rw [mul_comm,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hx => stable_local (mem_inter.mp (hF hx)).1

theorem slab_capacity (h : Strips P B q t) (hu : ‖u‖ = 1) (hd : code u ∈ codes P)
    (hi : activeSlab P u B q t i) :
    (slab P u B t i).card ≤ 4*(node (codes P) (t/q^2) (code u)).card := by
  have hp := h.size.pos
  have ht := h.size.start
  have hv := h.narrow
  have hm : 1 ≤ (node (codes P) (t/q^2) (code u)).card :=
    card_pos.mpr ⟨code u,mem_node.mpr ⟨hd,by rw [dist_self]; positivity⟩⟩
  have hc := capacity_of_strip h.regular.gen (by decide : 2 ≤ (2:ℕ))
    (by positivity : 0 ≤ t/q^2) (by positivity : 0 < q/2) (code u) u hu rfl
    (slab P u B t i) (slab_sub ..)
    (fun _ hx _ hy => (slab_width h hx hy).trans (by linarith)) (by
      obtain ⟨x,hx,y,hy,hxy⟩ := hi
      exact ⟨y,hy,x,hx,by push_cast; linarith⟩)
  unfold budget at hc
  have hm' : (1:ℝ) ≤ (node (codes P) (t/q^2) (code u)).card := by exact_mod_cast hm
  push_cast at hc
  have h' : ((slab P u B t i).card:ℝ) ≤ 4*(node (codes P) (t/q^2) (code u)).card := by
    norm_num at hc
    linarith
  exact_mod_cast h'

theorem slab_cone (h : Strips P B q t) (hu : ‖u‖ = 1)
    (hf : Representatives A (slab P u B t i) F q L) : Cone F u (t/q^2) := by
  intro x hx y hy hxy
  have hne : x ≠ y := fun he => hxy.ne (congrArg Complex.re he)
  have hlen := hf.sep _ hx _ hy hne
  have ht := h.size.start
  have hp := h.size.pos
  rw [det_code hu (sub_ne_zero.mpr hne.symm),div_le_iff₀ (hp.trans hlen),det_diff]
  linarith [slab_width h (hf.sub hy) (hf.sub hx),h.narrow,
    mul_le_mul_of_nonneg_left hlen.le (by positivity : 0 ≤ t/q^2),
    show 0 ≤ t*B from mul_nonneg ht.le h.positive.le]

end Directions.BandGap.Escape28
