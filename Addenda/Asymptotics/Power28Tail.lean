module

public import Addenda.Asymptotics.Power28Eyes

/-!
# Uniform finite control of large packets above a fixed quota
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P T W : Finset ℂ} {Z : ℂ → ℂ} {B q t u r s : ℝ} {J U b i j R : ℕ}

theorem few_windows {m n : ℕ} (hr : 2*b ≤ R) (hR : 0 < R) (hJ : J ≤ R)
    (hn : n < R^16) (hm : m*R^10 ≤ 2*n) :
    b^2*(m^2*J) ≤ n := by
  have h₁ : 4*b^2*J ≤ R^4 := by
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hr 2) hJ
    linarith only [hh, Nat.pow_le_pow_right (show 0 < R from hR) (show 3 ≤ 4 by decide)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < R^20 by positivity)
  calc
    b^2*(m^2*J)*R^20 = (m*R^10)^2*(b^2*J) := by ring
    _ ≤ (2*n)^2*(b^2*J) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)
    _ = n*(n*(4*b^2*J)) := by ring
    _ ≤ n*(R^16*R^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn.le h₁)
    _ = n*R^20 := by ring

theorem big_front (h : Strips P B q t) (hW : Local P W u r J)
    (hu : Sparse P s U) (hs : 0 < s) (hs' : s ≤ 1)
    (hg : 32*t*B^3 ≤ u*s^4) (hu' : b^2*U ≤ P.card)
    (hr : 2*b ≤ R) (hR : 0 < R) (hJ : J ≤ R) (hn : P.card < R^16)
    (hcap : (codes P).card ≤ 2*P.card) (hsep : BandGap.Apart T (t/q^2))
    (hQ : ∀ d ∈ T, R^10 ≤ quota P q t d) :
    b*(front P T W q t).card ≤ 2*P.card^2 := by
  have hm := (sum_le_sum hQ).trans ((cap_sum (codes P) hsep le_rfl).trans hcap)
  rw [sum_const,smul_eq_mul] at hm
  have ha := few_windows hr hR hJ hn hm
  have hsub : front P T W q t ⊆ P ×ˢ P :=
    inter_subset_left.trans (product_subset_product hW.sub Subset.rfl)
  have hh := fork_estimate hsub hu
    (fun _ hx _ hy hxy => double_eyes h hW hu hs hs' hg hx hy hxy)
  have hz : (b*(front P T W q t).card)^2 ≤ (2*P.card^2)^2 := by
    linarith only [Nat.mul_le_mul_left (b^2) hh,Nat.mul_le_mul_left (P.card^3) hu',
      Nat.mul_le_mul_left (P.card^3) ha,Nat.zero_le (P.card^4)]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hz

def above (P T : Finset ℂ) (q t : ℝ) (j : ℕ) :=
  T.filter fun d => (2^j)^10 ≤ quota P q t d

def band (P T : Finset ℂ) (q t : ℝ) (j : ℕ) :=
  above P T q t j \ above P T q t (j+1)

theorem band_scale (P T : Finset ℂ) (q t : ℝ) (j : ℕ) :
    Scale P (band P T q t j) q t (2^j) := by
  intro d hd
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
  obtain ⟨hd,hl⟩ := mem_filter.mp hd
  have hh : quota P q t d < (2^(j+1))^10 :=
    lt_of_not_ge fun he => hn (mem_filter.mpr ⟨hd,he⟩)
  rw [pow_succ 2 j,mul_pow] at hh
  exact ⟨hl,hh.le.trans_eq (by ring)⟩

theorem band_split (P T W : Finset ℂ) (q t : ℝ) (j : ℕ) :
    (front P (above P T q t j) W q t).card ≤
      (front P (band P T q t j) W q t).card +
      (front P (above P T q t (j+1)) W q t).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro e he
  obtain ⟨he,hh⟩ := mem_inter.mp he
  obtain ⟨d,hd,hp⟩ := mem_biUnion.mp hh
  by_cases hm : d ∈ above P T q t (j+1)
  · exact mem_union_right _ (mem_inter.mpr ⟨he,mem_biUnion.mpr ⟨d,hm,hp⟩⟩)
  exact mem_union_left _ (mem_inter.mpr ⟨he,mem_biUnion.mpr
    ⟨d,mem_sdiff.mpr ⟨hd,hm⟩,hp⟩⟩)

theorem Roll.total {j : ℕ} (h : Roll P T Z B q t r i) (hW : Local P W u r J)
    (hu : Sparse P s U) (hs : 0 < s) (hs' : s ≤ 1)
    (hg : 32*t*B^3 ≤ u*s^4) (hu' : b^2*U ≤ P.card)
    (hi : r^(i+1) ≤ u) (hi' : P.card < 2^(i+1))
    (hb : 0 < b) (hr : 2*b ≤ 2^j) (hJ : J ≤ 2^j) (hjq : r^(j+1) ≤ q) :
    b*2^j*(Escape28.front P (above P T q t j) W q t).card ≤
      2*2^j*P.card^2 + 4*stripCharge*b*P.card^2 := by
  rcases lt_or_ge P.card ((2^j)^16) with hn|hn
  · have he := big_front h.strips hW hu hs hs' hg hu' hr (by positivity) hJ hn h.cap
      (h.sep.mono (show above P T q t j ⊆ T from filter_subset _ _))
      (fun _ hd => (mem_filter.mp hd).2)
    linarith only [Nat.mul_le_mul_left (2^j) he,Nat.zero_le (stripCharge*b*P.card^2)]
  have hj : j ≤ i := by
    have he := (Nat.le_self_pow (by decide : 16 ≠ 0) (2^j : ℕ)).trans hn
    by_contra hp
    exact hi'.not_ge ((Nat.pow_le_pow_right (by decide) (show i+1 ≤ j by omega)).trans he)
  have hsub : band P T q t j ⊆ T := sdiff_subset.trans (filter_subset _ _)
  have hR : 2 ≤ 2^j := by omega
  have hF := (h.mono hsub).front hj hjq hR hJ hn hi (band_scale P T q t j) hW
  have hstep : 2^j ≤ (2:ℕ)^(j+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have ih := h.total (j := j+1) hW hu hs hs' hg hu' hi hi' hb (hr.trans hstep) (hJ.trans hstep)
    (h.advance hjq)
  have hscale : (2:ℕ)^(j+1) = 2*2^j := by ring
  linarith only [Nat.mul_le_mul_left (b*2^j) (band_split P T W q t j),
    Nat.mul_le_mul_left b hF,
    show b*(2*2^j)*(Escape28.front P (above P T q t (j+1)) W q t).card ≤
      2*(2*2^j)*P.card^2 + 4*stripCharge*b*P.card^2 from hscale ▸ ih]
termination_by i+1-j
decreasing_by omega

end Directions.BandGap.Escape28.Power28

