/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudCompact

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

def hits (F : Packet D) (n : ℕ) (V : Set MacroPoint) :=
  (F.horizon n).filter fun i => F.site n i ∈ V

theorem AlongLimit.few (h : F.AlongLimit π) {V : Set MacroPoint}
    (hc : IsClosed V) (hz : ∀ z ∈ (π:Measure MacroPoint).support, z ∉ V) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ((F.hits n V).card:ℝ) < ε*F.size n := by
  have hv : (π:Measure MacroPoint) V = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      (Filter.Eventually.mono (Measure.support_mem_ae (μ:=(π:Measure MacroPoint))) hz)
  have h₀ : 0 < (D.A:ℝ) := by exact_mod_cast D.axis
  filter_upwards [Empirical.above h hc hv (show 0 < ε/(3*D.A) by positivity)]
    with n hn
  rw [law_card _ _ hc.measurableSet,div_lt_div_iff₀ (by exact_mod_cast
    (F.horizon_nonempty n).card_pos : 0 < ((F.horizon n).card:ℝ)) (by positivity)] at hn
  unfold hits
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 3*(D.A:ℝ) by positivity)
  linarith only [hn,mul_le_mul_of_nonneg_left (F.horizon_scale n).2 hε.le]

theorem AlongLimit.lower (h : F.AlongLimit π) {V : Set MacroPoint}
    (ho : IsOpen V) {z : MacroPoint} (hz : z ∈ (π:Measure MacroPoint).support)
    (hv : z ∈ V) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      δ * F.size n < ((F.hits n V).card:ℝ) := by
  obtain ⟨δ,hδ,he⟩ := Empirical.below h ho
    ((Measure.mem_support_iff_forall _).mp hz _ (ho.mem_nhds hv))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with n hn
  rw [law_card _ _ ho.measurableSet,lt_div_iff₀ (by exact_mod_cast
    (F.horizon_nonempty n).card_pos : 0 < ((F.horizon n).card:ℝ))] at hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (F.horizon_scale n).1 hδ.le) hn

theorem AlongLimit.many (h : F.AlongLimit π) {V : Set MacroPoint}
    {z : MacroPoint} (hz : z ∈ (π:Measure MacroPoint).support)
    (hne : z ≠ far) (hv : V ∈ 𝓝 z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∃ X : Finset (people x L),
      δ * F.size n < (X.card:ℝ) ∧ ∀ p ∈ X, p.val ∈ F.horizon n ∧ F.point n p ∈ V := by
  obtain ⟨W,hw,ho,hz'⟩ := mem_nhds_iff.mp (inter_mem hv
    (isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({far}ᶜ : Set MacroPoint) from hne)))
  obtain ⟨δ,hδ,hh⟩ := h.lower ho hz hz'
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with n hn
  have he (i : ℤ) (hi : i ∈ F.hits n W) :
      ∃ p : people x L, p.val=i ∧ F.point n p ∈ V := by
    have hm := hw (mem_filter.mp hi).2
    obtain ⟨p,hp,_,hs⟩ := site_ne (show F.site n i ≠ far from hm.2)
    exact ⟨p,hp,hs ▸ hm.1⟩
  refine ⟨(F.hits n W).subtype (fun i => i ∈ people x L),?_,?_⟩
  · rw [card_subtype,filter_true_of_mem]
    · exact hn
    intro i hi
    obtain ⟨p,rfl,_⟩ := he i hi
    exact p.property
  intro p hp
  have hh' := mem_subtype.mp hp
  obtain ⟨q,hq,hq'⟩ := he p hh'
  exact ⟨(mem_filter.mp hh').1,(Subtype.ext hq : q=p) ▸ hq'⟩

theorem AlongLimit.meets (h : F.AlongLimit π) {V : Set MacroPoint}
    (hc : IsClosed V) (hε : 0 < ε)
    (he : ∀ᶠ n in atTop, ε * F.size n ≤ ((F.hits n V).card:ℝ)) :
    ∃ z ∈ (π:Measure MacroPoint).support, z ∈ V := by
  by_contra! hn
  obtain ⟨_,ht,ht'⟩ := (he.and (h.few hc hn hε)).exists
  exact ht'.not_ge ht

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
