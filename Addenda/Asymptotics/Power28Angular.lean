module

public import Addenda.Asymptotics.Power28Remaining

/-!
# A power bound for a label subset carrying almost all sample edges
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {P S G : Finset ℂ} {ρ r η α B M M' : ℝ} {b J H K : ℕ} {d : ℂ}

structure Angular (P S : Finset ℂ) (H : ℕ) (M η : ℝ) : Prop where
  sub : S ⊆ codes P
  localCount : ∀ d ∈ S, ((node (codes P) ((P.card:ℝ)^H)⁻¹ d).card:ℝ) ≤ M
  power : ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r → ((node S r z).card:ℝ) ≤ M*(1+P.card*r^η)

theorem Angular.mono (h : Angular P S H M η) (hm : M ≤ M') :
    Angular P S H M' η := by
  refine ⟨h.sub,fun d hd => (h.localCount d hd).trans hm,?_⟩
  intro z r hr
  exact (h.power z r hr).trans (mul_le_mul_of_nonneg_right hm (by positivity))

def envelope (J K : ℕ) (η : ℝ) := 1+(K:ℝ)+2*divisor J*(2:ℝ)^η

theorem envelope_one (J K : ℕ) (η : ℝ) : 1 ≤ envelope J K η := by
  unfold envelope
  linarith [show 0 ≤ 2*(divisor J:ℝ)*(2:ℝ)^η by positivity,
    show 0 ≤ (K:ℝ) by positivity]

theorem spared_angular (hfit : MeshFit B ρ α H) (hη : 0 < η)
    (he : (ρ^2)^η = (2:ℝ)⁻¹) (hp : 0 < P.card)
    (hcap : (codes P).card ≤ 2*P.card) (b J K : ℕ) :
    Angular P (spared P ρ b J H K) H (envelope J K η) η := by
  let S := spared P ρ b J H K
  have hM : (K:ℝ) ≤ envelope J K η := by
    unfold envelope
    linarith [show 0 ≤ 2*(divisor J:ℝ)*(2:ℝ)^η by positivity]
  have hC : 2*(divisor J:ℝ)*(2:ℝ)^η ≤ envelope J K η :=
    le_add_of_nonneg_left (by positivity)
  have hlocal (d) (hd : d ∈ S) :
      ((node (codes P) ((P.card:ℝ)^H)⁻¹ d).card:ℝ) ≤ envelope J K η :=
    (Nat.cast_le.mpr (mem_filter.mp hd).2).trans hM
  refine ⟨spared_sub ..,hlocal,?_⟩
  intro z r hr
  have h₀ : 0 ≤ envelope J K η := zero_le_one.trans (envelope_one ..)
  rcases (node S r z).eq_empty_or_nonempty with hz|⟨d,hd⟩
  · change ((node S r z).card:ℝ) ≤ _
    rw [hz,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hd,hd'⟩ := mem_node.mp hd
  have hsub : node S r z ⊆ node S (2*r) d := by
    intro p h
    obtain ⟨hp,hp'⟩ := mem_node.mp h
    refine mem_node.mpr ⟨hp,(dist_triangle _ z _).trans ?_⟩
    rw [dist_comm d]
    linarith
  apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
  rcases hr.eq_or_lt with hr|hr
  · have hsmall : node S (2*r) d ⊆ node (codes P) ((P.card:ℝ)^H)⁻¹ d := by
      have hv : 2*r ≤ ((P.card:ℝ)^H)⁻¹ := by rw [← hr,mul_zero]; positivity
      exact (node_mono S d hv).trans (filter_subset_filter _ (spared_sub ..))
    have hh := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsmall)).trans (hlocal d hd)
    apply hh.trans
    exact le_mul_of_one_le_right h₀ (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hr.le _)))
  have hh := spared_at hfit hη he hp hcap hd (show 0 < 2*r by positivity)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le] at hh
  apply hh.trans
  linarith only [hM,mul_le_mul_of_nonneg_right hC (show 0 ≤ (P.card:ℝ)*r^η by positivity)]

theorem picker (h : ArcData P G B ρ α b H)
    (hη : 0 < η) (he : (ρ^2)^η = (2:ℝ)⁻¹)
    (hcap : (codes P).card ≤ 2*P.card)
    (hb : 8*b ≤ 2^J) (hJ : 128*b^3 ≤ 2^J)
    (hs : Sparse P (mesh ρ J*B) (P.card/(64*b^4)))
    (ht : b*(busy P ((P.card:ℝ)^H)⁻¹ K).card ≤ P.card^2) :
    ∃ S, Angular P S H (envelope J K η) η ∧
      b*(visits P (codes P \ S)).card ≤ 4*P.card^2 := by
  have hl := h.trouble_size hb hJ hs (Nat.mul_div_le ..)
  exact ⟨_,spared_angular h.fit hη he h.size hcap b J K,omitted_visits h.gen hcap hl ht⟩

theorem pick_layer (hp : 0 < ρ) (hu : ρ < 1) (B : ℝ) (b : ℕ) (hr : 0 < r) :
    ∃ J, 8*b ≤ 2^J ∧ 128*b^3 ≤ 2^J ∧ mesh ρ J*B ≤ r := by
  have ht := ((mesh_limit hp hu).mul_const B).eventually_lt_const
    (show 0*B < r by simpa using hr)
  obtain ⟨J,h₁,h₂,h₃⟩ :=
    ((eventually_ge_atTop (8*b)).and ((eventually_ge_atTop (128*b^3)).and ht)).exists
  exact ⟨J,h₁.trans Nat.lt_two_pow_self.le,h₂.trans Nat.lt_two_pow_self.le,h₃.le⟩

end Directions.BandGap.Escape28.Power28

namespace Directions.BandGap.Escape28

open MeasureTheory Filter Power28
open scoped Topology

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c : ℝ}

/-- At fixed isotropic limit, the polynomial angular resolution and power
exponent precede the tolerated fraction of removed directed edges. -/
theorem Limit.angle_power (h : Limit P μ Λ B c) (hc : c < 2) :
    ∃ H : ℕ, 0 < H ∧ ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ, 0 < k →
      ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i in atTop, ∃ S,
        Angular (P i) S H M η ∧ k*(visits (P i) (codes (P i) \ S)).card ≤ (P i).card^2 := by
  obtain ⟨D,a,hD,_,hfix⟩ := h.fixed hc
  obtain ⟨_,_,hf⟩ := hfix 1 (by decide)
  obtain ⟨α,hα,A,hA,ha⟩ := h.power_trim hc
  obtain ⟨H,hH,hangle⟩ := h.angle_tight hc
  obtain ⟨ρ,hfit⟩ := mesh_choice (show 1 ≤ 8*(D+1) by linarith) hα H
  have hp := hfit.pos
  obtain ⟨η,hη,he⟩ := half_exp (pow_pos hp 2) (pow_lt_one₀ hp.le hfit.small (by decide))
  refine ⟨H,hH,η,hη,?_⟩
  intro k hk
  let b := 4*k
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨K,hK⟩ := hangle b hb
  obtain ⟨r,hr,hs⟩ := h.sparse (show 0 < 64*b^4 by positivity)
  obtain ⟨J,h₁,h₂,h₃⟩ := pick_layer hp hfit.small (D+1) b hr
  refine ⟨envelope J K η,envelope_one ..,?_⟩
  filter_upwards [hf,hK,hs,ha (4*b) (by positivity)] with i hi hki hsi hai
  have hsub : P i \ (P i \ A i) ⊆ A i := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact of_not_not fun he => hn (mem_sdiff.mpr ⟨hx,he⟩)
  have hdata : ArcData (P i) (P i \ A i) (D+1) ρ α b H :=
    ⟨hi.1.general,hi.1.size,fun x hx y hy => (hi.1.diam x hx y hy).trans (by linarith),
      hfit,(fun j _ x hx => (hA i).2.1 x hx _ (by
        have : 0 < D+1 := by linarith
        unfold mesh
        positivity)),sdiff_subset,(Nat.mul_le_mul_left _ (card_le_card hsub)).trans hai⟩
  obtain ⟨S,hS,hvis⟩ := picker hdata hη he hi.1.cap h₁ h₂ (hsi.mono h₃) hki
  refine ⟨S,hS,?_⟩
  unfold b at hvis
  linarith only [hvis]

end Directions.BandGap.Escape28

