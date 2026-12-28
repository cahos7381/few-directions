module

public import Directions.Margin.Sift27Neighbors

/-!
# A row with a close retained companion never exhausts a small group
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}

theorem mate_short (g : Geometry P a q R B) (hr : Rows P A a q R s r Y)
    (hx : x ∈ A) : ‖s x-x‖ ≤ R/4 := by
  have hc := (hr.row x hx).near
  have hh : (r x)^2 ≤ 1 := by
    nlinarith [(hr.row x hx).pos,(hr.row x hx).small,g.one]
  linarith [mul_le_mul_of_nonneg_right hh g.radius.le]

theorem mate_height (g : Geometry P a q R B) (hr : Rows P A a q R s r Y)
    (hx : x ∈ A) (ht : r x ≤ t d) :
    ‖s x-x‖ ≤ t d / 2 * B := by
  have h := hr.row x hx
  have hl : r x ≤ 1 := h.small.trans g.one
  have hu : (r x)^2 ≤ t d := by nlinarith [h.pos]
  have hk := mul_le_mul hu (g.unit.trans g.wide) g.radius.le (h.pos.le.trans ht)
  linarith [h.near,norm_nonneg (s x-x)]

theorem spanning_height (g : Geometry P a q R B) (hr : Rows P A a q R s r Y)
    (hx : x ∈ A) (ht : r x ≤ t d) {u : ℂ} (hu : ‖u‖ = 1) (he : code u = d)
    (hy : y ∈ insert (s x) (insert x (neighbors P t R d x))) :
    |det u y - det u x| ≤ t d / 2 * B := by
  have hp := (hr.row x hx).pos.trans_le ht
  have hb : 0 < B := by linarith [g.wide]
  rcases mem_insert.mp hy with h | h'
  · rw [h,← det_diff]
    exact (det_bound hu _).trans (mate_height g hr hx ht)
  rcases mem_insert.mp h' with h | h''
  · rw [h,sub_self,abs_zero]; positivity
  have hne : y ≠ x := fun heq => not_own P t g.radius d x (heq ▸ h'')
  obtain ⟨hy',_,hc⟩ := mem_neighbors.mp h''
  have hh : dist (code u) (code (y-x)) ≤ 2 * (t d / 2) := by
    rw [he,show 2 * (t d / 2) = t d by ring]
    exact (mem_node.mp hc).2
  exact (height_of_label hu hne hh).trans
    (mul_le_mul_of_nonneg_left (g.dia _ hy' _ (hr.sub hx)) (by positivity))

theorem width_bound (g : Geometry P a q R B) (ht : 0 < t d) :
    t d * B ≤ t d / q * (R / (2*a)) / 2 := by
  have hp : 0 < a := by have := g.two; omega
  have ha : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hq := g.positive
  have hb : 0 < B := by linarith [g.wide]
  have hscale : 4 * a * (q*B) ≤ R := by
    linarith [g.width,mul_nonneg (sub_nonneg.mpr ha) (by positivity : 0 ≤ a*(q*B))]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hscale ht.le]

theorem row_capacity (g : Geometry P a q R B) (h : Packing (codes P) T a q t)
    (hr : Rows P A a q R s r Y) (hd : d ∈ T) (hl : little (codes P) a q t d)
    (hx : x ∈ A) (ht : r x ≤ t d) :
    ((neighbors P t R d x).card:ℝ) ≤ count (codes P) q t d - 1 := by
  have htwo := h.count_two g.positive g.one hd
  rcases (neighbors P t R d x).eq_empty_or_nonempty with h₀|⟨y,hy⟩
  · rw [h₀,card_empty,Nat.cast_zero]; linarith
  let W := insert (s x) (insert x (neighbors P t R d x))
  have hm := (hr.row x hx).mate
  have hW : W ⊆ P := insert_subset (mem_sdiff.mp hm).1
    (insert_subset (hr.sub hx) (filter_subset _ _))
  have hs : s x ∉ insert x (neighbors P t R d x) := by
    intro hh
    rcases mem_insert.mp hh with he|hh'
    · exact (mem_sdiff.mp hm).2 (he.symm ▸ hx)
    · linarith [(mem_neighbors.mp hh').2.1,mate_short g hr hx,g.radius]
  have ha : 0 < a := by have := g.two; omega
  have hq := g.positive
  have hR := g.radius
  have hp := h.pos d hd
  have hg : 0 < R/(2*a) := by positivity
  obtain ⟨u,hu,he⟩ := unit_of_code (h.sub hd)
  have h₁ : (a:ℝ)*(R/(2*a))=R/2 := by field_simp
  have h₂ := (mem_neighbors.mp hy).2.1
  have cap : (W.card:ℝ) ≤ budget P (t d / q) a d := by
    apply capacity_of_strip g.general g.two (by positivity : 0 ≤ t d / q) hg d u hu he W hW
    · intro v hv w hw
      have hv' := spanning_height g hr hx ht hu he hv
      have hw' := spanning_height g hr hx ht hu he hw
      apply le_trans _ (width_bound g hp)
      rw [abs_le] at hv' hw' ⊢
      constructor <;> linarith
    · exact ⟨x,mem_insert_of_mem (mem_insert_self ..),y,
        mem_insert_of_mem (mem_insert_of_mem hy),by rw [h₁]; exact h₂⟩
  have bound := cap.trans_lt (price_small g.inv hl)
  rw [show W = _ from rfl,card_insert_of_notMem hs,card_insert_of_notMem (not_own P t hR d x),
    Nat.cast_add,Nat.cast_add,Nat.cast_one] at bound
  change ((neighbors P t R d x).card:ℝ) + 1 + 1 < count (codes P) q t d + 2 at bound
  unfold count at bound ⊢
  have hlt : (neighbors P t R d x).card < (outerBall (codes P) q t d).card := by
    exact_mod_cast (show ((neighbors P t R d x).card:ℝ) <
      (outerBall (codes P) q t d).card by linarith)
  rw [le_sub_iff_add_le]
  exact_mod_cast hlt

end Directions.BandGap.Sift
