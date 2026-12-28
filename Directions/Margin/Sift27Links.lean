module

public import Directions.Margin.Sift27Budget

/-!
# Edges admitted simultaneously by the marked rows at both endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}

def admitted (A : Finset ℂ) (r t : ℂ → ℝ) (d x : ℂ) : Prop :=
  x ∈ A → r x ≤ t d

def links (P A : Finset ℂ) (r t : ℂ → ℝ) (R : ℝ) (d : ℂ) :=
  (edges P (innerBall (codes P) t d) (R/2)).filter fun e =>
    (e.1 ∈ A ∨ e.2 ∈ A) ∧ admitted A r t d e.1 ∧ admitted A r t d e.2

theorem links_edges (P A : Finset ℂ) (r t : ℂ → ℝ) (R : ℝ) (d : ℂ) :
    links P A r t R d ⊆ edges P (innerBall (codes P) t d) (R/2) := filter_subset _ _

theorem links_sub (P A : Finset ℂ) (r t : ℂ → ℝ) (R : ℝ) (d : ℂ) :
    links P A r t R d ⊆ incident P A := by
  intro e he
  obtain ⟨h₁,h₂,_⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_edges.mp h₁).1).1,h₂⟩

theorem links_swap (he : (x,y) ∈ links P A r t R d) : (y,x) ∈ links P A r t R d := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp he
  obtain ⟨h₅,h₆⟩ := mem_edges.mp h₁
  obtain ⟨⟨hx,hy,hne⟩,hlen⟩ := mem_long.mp h₅
  refine mem_filter.mpr ⟨mem_edges.mpr ⟨mem_long.mpr ⟨⟨hy,hx,hne.symm⟩,?_⟩,?_⟩,
    h₂.symm,h₄,h₃⟩
  · exact (norm_sub_rev y x).symm ▸ hlen
  · change code (y-x) ∈ _
    rw [code_sub_swap]
    exact h₆

theorem Packing.links_disjoint (h : Packing (codes P) T a q t)
    (A : Finset ℂ) (r : ℂ → ℝ) (R : ℝ) :
    (T : Set ℂ).PairwiseDisjoint (links P A r t R) := by
  intro d hd e he hne
  apply disjoint_left.mpr
  intro w hx hy
  exact disjoint_left.mp (h.disjoint hd he hne)
    (mem_edges.mp ((links_edges ..) hx)).2 (mem_edges.mp ((links_edges ..) hy)).2

theorem Packing.links_angle (h : Packing (codes P) T a q t)
    (hd : d ∈ T) {w} (hw : w ∈ links P A r t R d) :
    dist d (code (w.1-w.2)) ≤ q :=
  (mem_node.mp (mem_edges.mp ((links_edges ..) hw)).2).2.trans (h.small _ hd)

theorem Packing.serve (h : Packing (codes P) T a q t)
    (hs : Serves A T r Y t) (hq : 0 < q) (hu : 2*q ≤ 1)
    (hx : x ∈ A) (hy : y ∈ Y x) (hc : fan x y ∈ codes P)
    (hw : fan x y ∉ Sift.waste (codes P) T q t) :
    ∃ d ∈ T, r x ≤ t d ∧ fan x y ∈ innerBall (codes P) t d := by
  obtain ⟨d,hd,hr,hclose⟩ := hs x hx y hy
  refine ⟨d,hd,hr,?_⟩
  by_contra hn
  apply hw
  refine mem_biUnion.mpr ⟨d,hd,mem_sdiff.mpr ⟨mem_node.mpr ⟨hc,hclose.trans ?_⟩,hn⟩⟩
  rw [le_div_iff₀ hq]
  linarith [mul_le_mul_of_nonneg_left hu (h.pos _ hd).le]

end Directions.BandGap.Sift
