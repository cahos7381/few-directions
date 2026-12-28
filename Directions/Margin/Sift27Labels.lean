module

public import Directions.Margin.Sift27Rows

/-!
# Selecting disjoint variable-radius balls which see all regular rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R : ℝ}
  {s : ℂ → ℂ} {r t : ℂ → ℝ} {Y : ℂ → Finset ℂ}

structure Rows (P A : Finset ℂ) (a : ℕ) (q R : ℝ)
    (s : ℂ → ℂ) (r : ℂ → ℝ) (Y : ℂ → Finset ℂ) : Prop where
  sub : A ⊆ P
  row : ∀ p ∈ A, Row P A a q R p (s p) (r p) (Y p)

theorem make_rows (hg : General P) (hm : (lines P).card ≤ 2 * P.card)
    (hd : Deletion P A a q R) (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q)
    (hu : q ≤ 1) (hthin : Thin P a R) :
    ∃ s r Y, Rows P A a q R s r Y := by
  choose! s r Y h using fun p hp => choose_row hg hm hd ha hR hq hu hthin (p:=p) hp
  exact ⟨s,r,Y,hd.sub,h⟩

/-- A collection of disjoint regular balls in the code metric. -/
structure Packing (D T : Finset ℂ) (a : ℕ) (q : ℝ) (t : ℂ → ℝ) : Prop where
  good : ∀ d ∈ T, Good D a q (t d) d
  pos : ∀ d ∈ T, 0 < t d
  small : ∀ d ∈ T, t d ≤ q
  sep : ∀ d ∈ T, ∀ e ∈ T, d ≠ e → t d + t e < dist d e

def Serves (A T : Finset ℂ) (r : ℂ → ℝ) (Y : ℂ → Finset ℂ) (t : ℂ → ℝ) : Prop :=
  ∀ p ∈ A, ∀ y ∈ Y p, ∃ d ∈ T, r p ≤ t d ∧ dist d (fan p y) ≤ 2 * t d

def sources (A : Finset ℂ) (Y : ℂ → Finset ℂ) := A.biUnion fun p => (Y p).image (fan p)

theorem row_radius (h : Rows P A a q R s r Y) :
    ∃ t : ℂ → ℝ, ∀ d ∈ sources A Y,
      Good (codes P) a q (t d) d ∧ 0 < t d ∧ t d ≤ q ∧
      ∀ p ∈ A, ∀ y ∈ Y p, fan p y = d → r p ≤ t d := by
  have hex (d) (hd : d ∈ sources A Y) :
      ∃ u, Good (codes P) a q u d ∧ 0 < u ∧ u ≤ q ∧
        ∀ p ∈ A, ∀ y ∈ Y p, fan p y = d → r p ≤ u := by
    let W := A.filter fun p => d ∈ (Y p).image (fan p)
    obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hd
    obtain ⟨p,hp,hmax⟩ := W.exists_max_image r ⟨x,mem_filter.mpr ⟨hx,hxy⟩⟩
    obtain ⟨hpa,hpy⟩ := mem_filter.mp hp
    obtain ⟨y,hy,hdy⟩ := mem_image.mp hpy
    have hr := h.row _ hpa
    refine ⟨r p,hdy ▸ hr.good y hy,hr.pos,hr.small,?_⟩
    exact fun z hz w hw he => hmax z (mem_filter.mpr ⟨hz,mem_image.mpr ⟨w,hw,he⟩⟩)
  choose! t ht using hex
  exact ⟨t,ht⟩

theorem pack (h : Rows P A a q R s r Y) :
    ∃ T t, Packing (codes P) T a q t ∧ Serves A T r Y t := by
  obtain ⟨t,ht⟩ := row_radius h
  obtain ⟨T,hT,hsep,hcov⟩ := greedy (sources A Y) (fun d => -t d)
    (fun d e => dist d e ≤ t d + t e)
    (fun d e h => by simpa only [dist_comm d e,add_comm (t d) (t e)] using h)
  refine ⟨T,t,⟨fun d hd => (ht d (hT hd)).1,fun d hd => (ht d (hT hd)).2.1,
    fun d hd => (ht d (hT hd)).2.2.1,
    fun d hd e he hne => not_le.mp (hsep d hd e he hne)⟩,?_⟩
  intro p hp y hy
  let d := fan p y
  have hd : d ∈ sources A Y := mem_biUnion.mpr ⟨p,hp,mem_image_of_mem (fan p) hy⟩
  have hl : r p ≤ t d := (ht d hd).2.2.2 p hp y hy rfl
  by_cases hmem : d ∈ T
  · exact ⟨d,hmem,hl,by rw [show fan p y = d from rfl,dist_self]; linarith [(ht d hd).2.1]⟩
  obtain ⟨e,he,hneg,hclose⟩ := hcov d hd hmem
  have hle : t d ≤ t e := neg_le_neg_iff.mp hneg
  exact ⟨e,he,hl.trans hle,by rw [dist_comm]; exact hclose.trans (by linarith)⟩

end Directions.BandGap.Sift
