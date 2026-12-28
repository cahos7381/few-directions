module

public import Directions.Classification.Escape28Supply
public import Directions.Classification.Escape28Arcs

/-!
# Two staggered partitions into thin parallel strips

A common window exists for each long edge. Windows of the same parity
are disjoint for each direction. Angular windows need not have bounded weight.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28
open Wiring

variable {P T : Finset ℂ} {q t B : ℝ} {a L U : ℕ} {p x y d u : ℂ} {i j : ℤ}

def Sparse (P : Finset ℂ) (q : ℝ) (U : ℕ) :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ x ∈ P, (P.filter fun y => |det u y-det u x| ≤ q).card ≤ U

theorem Sparse.ball (hs : Sparse P q U) (hx : x ∈ P) : (node P q x).card ≤ U := by
  apply le_trans _ (hs 1 norm_one x hx)
  apply card_le_card
  intro y hy
  obtain ⟨hy,hd⟩ := mem_node.mp hy
  rw [dist_comm,dist_eq_norm] at hd
  exact mem_filter.mpr ⟨hy,by rw [← det_diff]; exact (det_bound norm_one _).trans hd⟩

structure Strips (P : Finset ℂ) (B q t : ℝ) : Prop where
  regular : Regular P
  size : Size q t
  positive : 0 < B
  diam : ∀ p ∈ P, ∀ z ∈ P, ‖p-z‖ ≤ B
  narrow : 8*(t*B) ≤ (t/q^2)*q
  thin : (t/q^2)*B ≤ q

theorem make_strips (hs : Slack P B a q) (hr : Regular P) (hb : 0 < B)
    (h : Size q t) (ht : t ≤ q^4) : Strips P B q t := by
  have ha : (2:ℝ) ≤ a := by exact_mod_cast hs.two
  have hp := h.pos
  have hs' := h.start
  have hw : 8*B*q ≤ 1 := by
    linarith [hs.thin,mul_le_mul_of_nonneg_right (show 4 ≤ (a:ℝ)^2 by nlinarith)
      (show 0 ≤ B*q by positivity)]
  refine ⟨hr,h,hb,hs.diam,?_,?_⟩
  · field_simp
    linarith
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht hb.le,
      mul_le_mul_of_nonneg_right hw (show 0 ≤ q^3 by positivity),
      show 0 ≤ q^3 by positivity]

def slots (u : ℂ) (B t : ℝ) (x : ℂ) := BandGap.windows 2 (t*B) (det u x)

def slab (P : Finset ℂ) (u : ℂ) (B t : ℝ) (i : ℤ) := under P (slots u B t) i

def activeSlab (P : Finset ℂ) (u : ℂ) (B q t : ℝ) (i : ℤ) :=
  ∃ x ∈ slab P u B t i, ∃ y ∈ slab P u B t i, q < ‖x-y‖

theorem slab_mem : x ∈ slab P u B t i ↔ x ∈ P ∧ i ∈ slots u B t x := mem_filter

theorem slab_sub (P : Finset ℂ) (u : ℂ) (B t : ℝ) (i : ℤ) :
    slab P u B t i ⊆ P := filter_subset _ _

theorem slab_order (h : Strips P B q t)
    (hx : x ∈ slab P u B t i) (hy : y ∈ slab P u B t j)
    (he : i%2 = j%2) (hlt : i < j) : det u x < det u y := by
  have hp := mul_pos h.size.start h.positive
  have h₁ := (mem_Ico.mp (slab_mem.mp hx).2).1
  have h₂ := (mem_Ico.mp (slab_mem.mp hy).2).2
  by_contra! hh
  have h₃ := Int.floor_mono ((div_le_div_iff_of_pos_right hp).mpr hh)
  omega

theorem slab_disjoint (h : Strips P B q t) (u : ℂ) (he : i%2 = j%2) (hne : i ≠ j) :
    Disjoint (slab P u B t i) (slab P u B t j) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact (lt_irrefl _) (slab_order h hx hy he hh)
  · exact (lt_irrefl _) (slab_order h hy hx he.symm hh)

theorem slab_apart (h : Strips P B q t) (he : i%2 = j%2) (hne : i ≠ j)
    {X Y : Finset ℂ} (hx : X ⊆ slab P u B t i) (hy : Y ⊆ slab P u B t j) :
    Apart X Y := by
  have H {i j : ℤ} {X Y : Finset ℂ} (h₀ : i%2 = j%2) (h₁ : i < j)
      (h₂ : X ⊆ slab P u B t i) (h₃ : Y ⊆ slab P u B t j) : Apart X Y := by
    refine Or.inl ⟨-u.im,u.re,?_⟩
    intro x hx' y hy'
    have hh := slab_order h (h₂ hx') (h₃ hy') h₀ h₁
    unfold coord
    unfold det at hh
    linarith
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact H he hh hx hy
  exact (H he.symm hh hy hx).symm

theorem slab_width (h : Strips P B q t) (hx : x ∈ slab P u B t i)
    (hy : y ∈ slab P u B t i) : |det u x - det u y| ≤ 2*(t*B) := by
  simpa only [Nat.cast_ofNat] using window_bound (a := 2)
    (mul_pos h.size.start h.positive) (slab_mem.mp hx).2 (slab_mem.mp hy).2

theorem slab_sparse (h : Strips P B q t) (hs : Sparse P q U)
    (hu : ‖u‖ = 1) (i : ℤ) : (slab P u B t i).card ≤ U := by
  rcases (slab P u B t i).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  apply le_trans _ (hs u hu x (slab_mem.mp hx).1)
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨(slab_mem.mp hy).1,(slab_width h hy hx).trans
    ((by linarith [mul_le_mul_of_nonneg_right h.size.scale h.positive.le] :
      2*(t*B) ≤ t/q^2*B).trans h.thin)⟩

theorem shared_slab (h : Strips P B q t) (hu : ‖u‖ = 1)
    (he : (x,y) ∈ packet P q t (code u)) :
    ∃ i, x ∈ slab P u B t i ∧ y ∈ slab P u B t i ∧ activeSlab P u B q t i := by
  obtain ⟨hl,hc⟩ := mem_edges.mp he
  obtain ⟨⟨hx,hy,hne⟩,hxy⟩ := mem_long.mp hl
  have hv : dist (code u) (code (x-y)) ≤ 2*t :=
    (mem_node.mp hc).2.trans (by linarith [h.size.start])
  have hz := (height_of_label hu hne hv).trans
    (mul_le_mul_of_nonneg_left (h.diam _ hx _ hy) h.size.start.le)
  have hs := common_windows 2 (mul_pos h.size.start h.positive) hz
  obtain ⟨i,hi⟩ := card_pos.mp hs
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  have h₁ : x ∈ slab P u B t i := slab_mem.mpr ⟨hx,hi⟩
  have h₂ : y ∈ slab P u B t i := slab_mem.mpr ⟨hy,hj⟩
  exact ⟨i,h₁,h₂,x,h₁,y,h₂,hxy⟩

end Directions.BandGap.Escape28
