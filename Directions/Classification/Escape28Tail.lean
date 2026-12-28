module

public import Directions.Classification.Escape28StripCount

/-!
# Uniform finite bound for long edges from weak points outside small packets
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P T A : Finset ℂ} {q t B : ℝ} {L U K R b : ℕ} {x y d : ℂ}

def tail (P T : Finset ℂ) (q t : ℝ) (L K : ℕ) :=
  (weak P t L ×ˢ P) ∩ remainder P (light P T q t K) q t

def tilted (P T : Finset ℂ) (q t : ℝ) (K : ℕ) :=
  (heavy P T q t K).filter fun d => t/q^2 < dist d (code I)

def steep (P : Finset ℂ) (q : ℝ) :=
  (P ×ˢ P).filter fun e => |det I e.2-det I e.1| ≤ q

def short (P : Finset ℂ) (q : ℝ) := (P ×ˢ P).filter fun e => dist e.1 e.2 ≤ q

theorem sum_by_first (P : Finset ℂ) (f : ℂ → ℂ → Prop) [∀ x, DecidablePred (f x)]
    (hf : ∀ x ∈ P, (P.filter (f x)).card ≤ U) :
    ((P ×ˢ P).filter fun e => f e.1 e.2).card ≤ P.card*U := by
  have he : ((P ×ˢ P).filter fun e => f e.1 e.2).card =
      ∑ x ∈ P, (P.filter (f x)).card := by simp_rw [count_one,sum_product]
  rw [he]
  exact sum_le_card_nsmul _ _ _ hf

theorem Sparse.steep (h : Sparse P q U) : (Escape28.steep P q).card ≤ P.card*U :=
  sum_by_first P (fun x y => |det I y-det I x| ≤ q) (h I norm_I)

theorem Sparse.short (h : Sparse P q U) : (Escape28.short P q).card ≤ P.card*U :=
  sum_by_first P (fun x y => dist x y ≤ q) fun _ hx => h.ball hx

theorem steep_of_window (h : Strips P B q t) (he : (x,y) ∈ packet P q t d)
    (hd : dist d (code I) ≤ t/q^2) : (x,y) ∈ steep P q := by
  obtain ⟨hl,hc⟩ := mem_edges.mp he
  obtain ⟨hx,hy,hne⟩ := (mem_long.mp hl).1
  have ha : dist (code I) (code (x-y)) ≤ 2*(t/q^2) := by
    rw [dist_comm] at hd
    apply (dist_triangle _ d _).trans
    linarith [(mem_node.mp hc).2,h.size.scale,h.size.start]
  have hp := h.size.start
  have hq := h.size.pos
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩
  change |det I y-det I x| ≤ q
  rw [abs_sub_comm]
  exact (height_of_label norm_I hne ha).trans
    ((mul_le_mul_of_nonneg_left (h.diam _ hx _ hy) (by positivity)).trans h.thin)

theorem tail_cover (h : Strips P B q t) (T : Finset ℂ) (L K : ℕ) :
    tail P T q t L K ⊆ front P (tilted P T q t K) (stable P q t L) q t ∪
      steep P q ∪ edges P (missing P T t) q ∪ (unstable P L q t ×ˢ P) := by
  rintro ⟨x,y⟩ he
  obtain ⟨hw,hr⟩ := mem_inter.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp hw
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hr
  by_cases hu : x ∈ unstable P L q t
  · exact mem_union_right _ (mem_product.mpr ⟨hu,hy⟩)
  apply mem_union_left
  by_cases hc : code (x-y) ∈ caps (codes P) T t
  · apply mem_union_left
    obtain ⟨d,hd,hc⟩ := mem_biUnion.mp hc
    have hp : (x,y) ∈ packet P q t d := mem_edges.mpr ⟨hl,hc⟩
    have hk : K < (node (codes P) (t/q^2) d).card :=
      lt_of_not_ge fun hh => hn (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,hh⟩,hp⟩)
    rcases lt_or_ge (t/q^2) (dist d (code I)) with h'|h'
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,hu⟩,hy⟩,
        mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hk⟩,h'⟩,hp⟩⟩)
    exact mem_union_right _ (steep_of_window h hp h')
  · have hv := (mem_long.mp hl).1
    exact mem_union_right _ (mem_edges.mpr ⟨hl,mem_sdiff.mpr
      ⟨code_sub_mem hv.1 hv.2.1 hv.2.2,hc⟩⟩)

theorem tail_count (h : Strips P B q t) (hu : Sparse P q U) (T : Finset ℂ) (L K : ℕ) :
    (tail P T q t L K).card ≤ (front P (tilted P T q t K) (stable P q t L) q t).card +
      P.card*(U + (missing P T t).card + (unstable P L q t).card) := by
  have hc := (card_le_card (tail_cover h T L K)).trans (card_union_le ..)
  refine hc.trans ?_
  rw [card_product]
  refine (Nat.add_le_add_right (card_union_le ..) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le ..) _) _).trans ?_
  linarith only [hu.steep,missing_bound h.regular.gen T t q]

theorem tail_bound (h : Strips P B q t) (hs : BandGap.Apart T (t/q^2))
    (ht : T ⊆ codes P) (hm : (codes P).card ≤ 2*P.card) (hu : Sparse P q U)
    (hr : 2 ≤ R) (hd : b*L*R ≤ K) (hR : 73728*b^2*L^2 ≤ R)
    (hU : 768*b^2*L^2*U ≤ P.card)
    (h₁ : b*U ≤ P.card) (h₂ : b*((missing P T t).card+(unstable P L q t).card) ≤ P.card) :
    b*(tail P T q t L K).card ≤ 10*P.card^2 := by
  let V := tilted P T q t K
  have hv : V ⊆ T := (filter_subset _ _).trans (filter_subset _ _)
  have hs' : BandGap.Apart V (t/q^2) := hs.mono hv
  have hn : ∀ d ∈ V, t/q^2 < dist d (code I) := fun _ hv => (mem_filter.mp hv).2
  have hd' : ∀ d ∈ V, b*L*R ≤ quota P q t d :=
    fun _ h' => hd.trans (mem_filter.mp (mem_filter.mp h').1).2.le
  have hf := front_bound h hs' (hv.trans ht) hn hm hu hr hd' hR hU
  linarith only [hf,Nat.mul_le_mul_left b (tail_count h hu T L K),
    Nat.mul_le_mul_left P.card h₁, Nat.mul_le_mul_left P.card h₂]

end Directions.BandGap.Escape28
