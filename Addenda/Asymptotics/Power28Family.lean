module

public import Addenda.Asymptotics.Power28Square

/-!
# Selecting a weighted family of direction windows on each quota interval
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P T S : Finset ℂ} {Z : ℂ → ℂ} {B q t r : ℝ} {R J i j : ℕ} {k : ℤ}
variable {F : ℂ × ℤ → Finset ℂ}

structure Roll (P T : Finset ℂ) (Z : ℂ → ℂ) (B q t r : ℝ) (i : ℕ) : Prop where
  strips : Strips P B q t
  cap : (codes P).card ≤ 2*P.card
  sub : T ⊆ codes P
  sep : BandGap.Apart T (t/q^2)
  rays : Supports T Z
  grad : Gradual (codes P) T q t r i
  pos : 0 < r
  small : r ≤ 1
  fine : ∀ j ≤ i, Strips P B (r^(j+1)) t
  far : ∀ d ∈ T, dilate t r i < dist d (code I)

def Scale (P T : Finset ℂ) (q t : ℝ) (R : ℕ) : Prop :=
  ∀ d ∈ T, R^10 ≤ quota P q t d ∧ quota P q t d ≤ 1024*R^10

theorem Roll.mono (h : Roll P T Z B q t r i) (hs : S ⊆ T) :
    Roll P S Z B q t r i :=
  ⟨h.strips,h.cap,hs.trans h.sub,h.sep.mono hs,fun d hd => h.rays d (hs hd),
    h.grad.mono hs,h.pos,h.small,h.fine,fun d hd => h.far d (hs hd)⟩

theorem Roll.bounds (h : Roll P T Z B q t r i) (j : ℕ) (hjq : r^(j+1) ≤ q) :
    r^(j+1) ≤ q ∧ t/q^2 ≤ dilate t r j ∧ 0 < dilate t r j := by
  have hp := h.pos
  have ht := h.strips.size.start
  exact ⟨hjq,div_le_div_of_nonneg_left ht.le (by positivity)
    (pow_le_pow_left₀ (by positivity) hjq _),by unfold dilate; positivity⟩

theorem Roll.advance (h : Roll P T Z B q t r i) (hjq : r^(j+1) ≤ q) :
    r^(j+1+1) ≤ q :=
  (pow_le_pow_of_le_one h.pos.le h.small (Nat.le_succ _)).trans hjq

theorem Roll.family (h : Roll P T Z B q t r i) (hj : j ≤ i) (hjq : r^(j+1) ≤ q)
    (hs : BandGap.Apart T (dilate t r j))
    (hf : ∀ v, Representatives ∅ (cell P Z B t v) (F v) (r^(j+1)) J) (k : ℤ) :
    Family P (cells P T Z B q t k) F := by
  have hq := (h.bounds j hjq).1
  have hr : r ≤ 1 := by linarith [h.small,h.strips.size.small]
  have hn (d) (hd : d ∈ T) : t/(r^(j+1))^2 < dist d (code I) :=
    (dilate_mono h.strips.size.start h.pos hr hj).trans_lt (h.far d hd)
  refine (cell_family (h.fine j hj) hs h.rays hn hf k).restrict ?_
  rintro ⟨d,l⟩ hv
  obtain ⟨hd,hl⟩ := cells_iff.mp hv
  obtain ⟨hpar,x,hx,y,hy,hxy⟩ := layer_iff.mp hl
  exact cells_iff.mpr ⟨hd,layer_iff.mpr ⟨hpar,x,hx,y,hy,hq.trans_lt hxy⟩⟩

theorem Roll.capacity (h : Roll P T Z B q t r i)
    (v : ℂ × ℤ) (hv : v ∈ cells P T Z B q t k) :
    (cell P Z B t v).card ≤ 4*quota P q t v.1 := by
  obtain ⟨d,l⟩ := v
  obtain ⟨hd,hi⟩ := cells_iff.mp hv
  obtain ⟨he,he'⟩ := h.rays d hd
  have hmem : code (Z d) ∈ codes P := he'.symm ▸ h.sub hd
  have hh := slab_capacity h.strips he hmem (layer_iff.mp hi).2
  rwa [he'] at hh

theorem Roll.charge (h : Roll P T Z B q t r i) (hj : j ≤ i) (hjq : r^(j+1) ≤ q)
    (hR : 2 ≤ 2^j) (hJ : J ≤ 2^j) (hn : (2^j)^16 ≤ P.card)
    (hs : Scale P T q t (2^j))
    (hf : ∀ v, Representatives ∅ (cell P Z B t v) (F v) (r^(j+1)) J) (k : ℤ) :
    2^j*(∑ v ∈ cells P T Z B q t k, (cell P Z B t v).card*(J*(F v).card)) ≤
      2048*squareCost*P.card^2 := by
  let w := fun v => (cell P Z B t v).card*(J*(F v).card)
  obtain ⟨S,hS,hs',hcost⟩ := h.grad.select h.sep hj (h.bounds j hjq).2.1 (h.bounds j hjq).2.2
    (show 0 < (2^j)^10 by positivity) (L := 1024) hs
    (fun d => ∑ l ∈ layers P (Z d) B q t k, w (d,l))
  rw [← sum_cells,← sum_cells] at hcost
  have h' := h.mono hS
  have hg := h'.family hj hjq hs' hf k
  have hh := family_charge hg (fun v => (cell P Z B t v).card)
    (fun v => quota P q t v.1) hR hJ hn
    (fun v hv => hs _ (hS (cells_iff.mp hv).1)) h'.capacity
    (fun v _ => card_le_card (hf v).sub) (cell_sum h.strips h'.sep h.cap Z k)
  rw [pow_succ] at hcost
  unfold w at hcost
  linarith only [Nat.mul_le_mul_left (2^j) hcost,hh]

end Directions.BandGap.Escape28.Power28

