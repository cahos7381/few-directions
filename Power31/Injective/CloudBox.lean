/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudMass

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

theorem in_hits {V : Set MacroPoint} (h₁ : i ∈ F.horizon n) (h₂ : F.site n i ∈ V) :
    i ∈ F.hits n V := mem_filter.mpr ⟨h₁,h₂⟩

variable {ξ : ProbabilityMeasure Row.Speed} {X v : ℝ}

theorem AlongLimit.box (h : F.AlongLimit π) (hl : BandLaw x L ξ)
    (hX : |X| ≤ 6) (p : people x L) (hδ : 0 < δ) :
    ∃ z ∈ (π:Measure MacroPoint).support, |z.1-X| < δ ∧ |z.2.1-along x L p| < δ := by
  let e := min (δ/3) (1/8)
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1/8 := min_le_right _ _
  have he'' : e ≤ δ/3 := min_le_left _ _
  obtain ⟨ρ,M,hρ,_,hr⟩ := hl.spatial.rectangles
    (Row.Trend.of_cofinite hl.position_growth) (hl.root p) he (by linarith)
      X (by linarith)
  let V : Set MacroPoint := {z | |z.1-X| ≤ e ∧ |z.2.1-along x L p| ≤ 2*e}
  have hv : IsClosed V := (isClosed_le (continuous_fst.sub continuous_const).abs
    continuous_const).inter (isClosed_le
      ((continuous_fst.comp continuous_snd).sub continuous_const).abs continuous_const)
  suffices ht : ∀ᶠ n in atTop, ρ * F.size n ≤ ((F.hits n V).card:ℝ) by
    obtain ⟨z,hz,h₁,h₂⟩ := h.meets hv hρ ht
    exact ⟨z,hz,by linarith,by linarith⟩
  filter_upwards [F.stages,F.size_grows.eventually (eventually_gt_atTop M)] with n hn hm
  have hs : F.size n ≤ |L*F.size n| :=
    (le_mul_of_one_le_left (F.size_pos n).le D.large.one).trans (le_abs_self _)
  obtain ⟨T,hT,hbox⟩ := hr 0 (L*F.size n) (hm.trans_le hs) (by rw [abs_zero]; positivity)
  refine (mul_le_mul_of_nonneg_left hs hρ.le).trans (hT.trans ?_)
  suffices hT' : T ⊆ F.hits n V by exact_mod_cast card_le_card hT'
  intro i hi
  obtain ⟨ha,hb⟩ := hbox i hi
  have hp : i ∈ people x L := by
    by_contra hh
    have hc : 3/4 < short x L i := marker_large hh
    have hc' : |short x L p| < 1/2 := marker_small x L p
    linarith only [abs_le.mp ha,hc,abs_lt.mp hc',he']
  let q : people x L := ⟨i,hp⟩
  rw [sub_zero,div_mul_eq_div_div] at hb
  change |(F.point n q).1-X| ≤ e at hb
  have hq : F.screened n q := by
    apply screened_iff.mpr
    linarith only [he',hb,hX,abs_sub_abs_le_abs_sub (F.point n q).1 X]
  refine in_hits (on_screen hn hq) ?_
  change F.site n q ∈ V
  rw [site_of hq]
  change |short x L q-short x L p| ≤ e at ha
  rw [short,short,marker_eq,marker_eq] at ha
  exact ⟨hb,abs_le.mpr (by change -(2*e) ≤ along x L q - _ ∧ along x L q - _ ≤ 2*e
                           constructor <;> linarith only [abs_le.mp ha])⟩

theorem AlongLimit.dense (h : F.AlongLimit π) (hl : BandLaw x L ξ)
    (hX : |X| ≤ 6) (hv : v ∈ speeds x L) (hδ : 0 < δ) :
    ∃ z ∈ (π:Measure MacroPoint).support, |z.1-X| < δ ∧ |z.2.1-v| < δ := by
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := Metric.mem_closure_iff.mp hv (δ/2) (by positivity)
  obtain ⟨z,hz,h₁,h₂⟩ := h.box hl hX p (show 0 < δ/2 by positivity)
  rw [Real.dist_eq,abs_sub_comm] at hp
  exact ⟨z,hz,by linarith, (abs_sub_le _ _ _).trans_lt (by linarith only [h₂,hp])⟩

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
