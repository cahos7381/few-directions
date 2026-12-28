module

public import Directions.Classification.Escape28Spread
public import Directions.Classification.Escape28Rows

/-!
# A positive proportion of vertices has bounded local multiplicity
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P T : Finset ℂ} {q t B : ℝ} {a K L : ℕ} {x y d : ℂ}

def weak (P : Finset ℂ) (t : ℝ) (L : ℕ) :=
  P.filter fun x => (node P (t^2) x).card ≤ L

def heavy (P T : Finset ℂ) (q t : ℝ) (K : ℕ) :=
  T.filter fun d => K < (node (codes P) (t/q^2) d).card

def missing (P T : Finset ℂ) (t : ℝ) := codes P \ caps (codes P) T t

theorem missing_bound (hg : General P) (T : Finset ℂ) (t q : ℝ) :
    (edges P (missing P T t) q).card ≤ P.card*(missing P T t).card :=
  edges_bound hg _ _

theorem weak_mono (P : Finset ℂ) (t : ℝ) (h : a ≤ L) : weak P t a ⊆ weak P t L := by
  intro x hx
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,hm.trans h⟩

theorem Size.weak (h : Size q t) (hg : General P)
    (he : (x,y) ∈ packet P q t d)
    (hk : (node (codes P) (t/q^2) d).card ≤ K) : x ∈ Escape28.weak P t K := by
  obtain ⟨hl,hc⟩ := mem_edges.mp he
  obtain ⟨⟨hx,hy,_⟩,hxy⟩ := mem_long.mp hl
  have hs : node P (t^2) x ⊆ P.filter fun z => ‖z-x‖ ≤ 2*t := by
    intro z hz
    obtain ⟨hz,ht⟩ := mem_node.mp hz
    rw [dist_comm,dist_eq_norm] at ht
    exact mem_filter.mpr ⟨hz,by linarith [h.short,h.start]⟩
  exact mem_filter.mpr ⟨hx,(card_le_card hs).trans ((h.mass hg hc hy hxy.le).trans hk)⟩

theorem Size.both (h : Size q t) (hg : General P)
    (he : (x,y) ∈ packet P q t d)
    (hk : (node (codes P) (t/q^2) d).card ≤ K) :
    x ∈ Escape28.weak P t K ∧ y ∈ Escape28.weak P t K := by
  refine ⟨h.weak hg he hk,h.weak hg (y := x) ?_ hk⟩
  obtain ⟨hl,hc⟩ := mem_edges.mp he
  obtain ⟨⟨hx,hy,hne⟩,hxy⟩ := mem_long.mp hl
  refine mem_edges.mpr ⟨mem_long.mpr ⟨⟨hy,hx,hne.symm⟩,?_⟩,?_⟩
  · change q < ‖y-x‖
    rwa [norm_sub_rev]
  · change code (y-x) ∈ _
    rwa [code_sub_swap]

theorem unserved (h : Size q t) (hg : General P) (T : Finset ℂ) (K : ℕ) :
    remainder P (heavy P T q t K) q t ⊆
      edges P (missing P T t) q ∪ (weak P t K ×ˢ P) := by
  rintro ⟨x,y⟩ he
  obtain ⟨hl,hn⟩ := mem_sdiff.mp he
  obtain ⟨hx,hy,hne⟩ := (mem_long.mp hl).1
  by_cases hc : code (x-y) ∈ caps (codes P) T t
  · obtain ⟨d,hd,hc⟩ := mem_biUnion.mp hc
    have hp : (x,y) ∈ packet P q t d := mem_edges.mpr ⟨hl,hc⟩
    have hk : (node (codes P) (t/q^2) d).card ≤ K :=
      le_of_not_gt fun h' => hn (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,h'⟩,hp⟩)
    exact mem_union_right _ (mem_product.mpr ⟨h.weak hg hp hk,hy⟩)
  · exact mem_union_left _ (mem_edges.mpr ⟨hl,mem_sdiff.mpr ⟨code_sub_mem hx hy hne,hc⟩⟩)

theorem supply (h : Size q t) (hs : Slack P B a q) (ht : T ⊆ codes P)
    (hsep : BandGap.Apart T (t/q^2)) (hm : a*(missing P T t).card ≤ 3*P.card) :
    P.card < a*(weak P t a).card := by
  let W := heavy P T q t a
  have hw : W ⊆ T := filter_subset _ _
  have hl := spread h hs (hw.trans ht) (hsep.mono (show (↑W : Set ℂ) ⊆ ↑T from hw))
    (fun _ hd => (mem_filter.mp hd).2.le)
  have hr := (card_le_card (unserved h hs.general T a)).trans (card_union_le ..)
  rw [card_product] at hr
  have hh := hr.trans (Nat.add_le_add_right (missing_bound hs.general T t q) _)
  apply Nat.lt_of_mul_lt_mul_left (a := P.card)
  linarith only [hl,Nat.mul_le_mul_left P.card hm,Nat.mul_le_mul_left a hh]

end Directions.BandGap.Escape28
