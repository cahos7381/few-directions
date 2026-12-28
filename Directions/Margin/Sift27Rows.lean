module

public import Directions.Margin.Sift27Select

/-!
# From a deleted vertex to its regular visible row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A T : Finset ℂ} {a : ℕ} {p s : ℂ} {q R : ℝ}

def far (P : Finset ℂ) (R : ℝ) (x : ℂ) := P.filter fun y => R ≤ ‖y-x‖

def Thin (P : Finset ℂ) (a : ℕ) (R : ℝ) : Prop :=
  ∀ x ∈ P, (P \ far P R x).card * a ≤ P.card

/-- The geometric scale and retained directions attached to a single marked point. -/
structure Row (P A : Finset ℂ) (a : ℕ) (q R : ℝ) (p s : ℂ) (r : ℝ) (Y : Finset ℂ) :
    Prop where
  mate : s ∈ P \ A
  pos : 0 < r
  small : r ≤ q
  near : ‖s-p‖ ≤ r^2 * R / 4
  sub : Y ⊆ far P R p
  count : (P \ Y).card * a ≤ 2 * P.card
  good : ∀ y ∈ Y, Good (codes P) a q r (fan p y)

theorem square_cutoff (T P : Finset ℂ) (a : ℕ) (q R : ℝ) :
    cutoff P a q R T = (q^(a*depth a P.card T.card))^2 * R / 4 := by
  rw [cutoff,← pow_mul,← pow_mul,Nat.mul_comm 2]

theorem row_density (hg : General P) (hT : Witness P a q R p T) (hR : 0 < R)
    (hq : 0 < q) (hu : q ≤ 1) (y : ℂ) (hy : y ∈ far P R p) :
    T.card ≤ (node (codes P) (q^(a*depth a P.card T.card)) (fan p y)).card := by
  let t := q^(a*depth a P.card T.card)
  have ht : 0 < t := by unfold t; positivity
  have hle : t ≤ 1 := pow_le_one₀ hq.le hu
  have hw : t^2*R ≤ R := mul_le_of_le_one_left hR.le (by nlinarith)
  have hcut := square_cutoff T P a q R
  have h₁ : cutoff P a q R T < R := by rw [hcut]; change t^2*R/4 < R; linarith
  have h₂ : 2 * cutoff P a q R T ≤ t * (R - cutoff P a q R T) := by
    rw [hcut]
    change 2*(t^2*R/4) ≤ t*(R-t^2*R/4)
    linarith [mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) hR.le,
      mul_le_mul_of_nonneg_left hw ht.le, mul_pos ht hR]
  exact dense hg hT.sub (Y := far P R p) (filter_subset _ _) hT.own hT.close
    (fun _ h => (mem_filter.mp h).2) h₁ ht.le h₂ (mem_image_of_mem (fan p) hy)

theorem choose_row (hg : General P) (hm : (lines P).card ≤ 2 * P.card)
    (hd : Deletion P A a q R) (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q)
    (hu : q ≤ 1) (hthin : Thin P a R) (hp : p ∈ A) :
    ∃ s r Y, Row P A a q R p s r Y := by
  obtain ⟨T,hT,s,hs,hclose⟩ := hd.marked p hp
  have htk : (2:ℝ) ≤ T.card := by exact_mod_cast hT.two
  have htn : (T.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hT.sub)
  have htk' : (0:ℝ) < T.card := by linarith
  let L := depth a P.card T.card
  have hL : 0 < L := depth_pos ha htk' htn
  have hm' : ((codes P).card:ℝ) ≤ 2 * P.card := by
    rw [← card_lines]
    exact_mod_cast hm
  have hsize := hm'.trans (depth_size ha htk' htn)
  have hf (x) (hx : x ∈ far P R p) : fan p x ∈ codes P := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact code_sub_mem h₁ (hd.sub hp) (by rintro rfl; simp at h₂; linarith)
  obtain ⟨r,hr,hru,Y,hY,hcount,hgood⟩ := select_row (codes P) (far P R p)
    (fan p) ha hL hq hu htk hsize hf
    (fun x hx => Nat.cast_le.mpr (row_density hg hT hR hq hu x hx))
  have hl : 0 < q^(a*L) := by positivity
  refine ⟨s,r,Y,hs,hl.trans_le hr,hru,?_,hY,?_,hgood⟩
  · rw [square_cutoff] at hclose
    exact hclose.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hr 2) hR.le) (by norm_num))
  · have hw : far P R p ⊆ P := filter_subset _ _
    have h₁ := hthin p (hd.sub hp)
    have h₂ := hcount.trans (card_le_card hw)
    have he : (P \ Y).card = (P \ far P R p).card + (far P R p \ Y).card := by
      rw [card_sdiff_of_subset (hY.trans hw),card_sdiff_of_subset hw,
        card_sdiff_of_subset hY]
      have := card_le_card hY
      have := card_le_card hw
      omega
    rw [he, add_mul]
    omega

end Directions.BandGap.Sift
