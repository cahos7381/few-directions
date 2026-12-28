module

public import Directions.Reduction.FeketeWindow

/-!
# The exponential error goes to zero at sublinear rank
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}

variable {ι : Type*} {L : Filter ι} {Q R I J : ι → Finset ℂ}
  {μ ν : Measure ℂ} {C α B : ℝ} {u : ι → ℂ} {a : ι → ℂ → ℂ}
  {f g : ι → ℂ → ℝ} {F G : ℂ → ℝ}

variable {b r : ι → ℕ} {d : ι → ℝ} {D E M : ℝ}

def Thin (L : Filter ι) (Q : ι → Finset ℂ) (r : ι → ℕ) :=
  Tendsto (fun i => (r i:ℝ)/((Q i).card:ℝ)) L (𝓝 0)

theorem Thin.twice (ht : Thin L Q r) : Thin L Q (fun i => 2*r i) := by
  unfold Thin at ht ⊢
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_zero,mul_div_assoc] using ht.const_mul 2

theorem overhead_limit (h : Cloud L Q I μ C α B) (ht : Thin L Q r)
    (hc : Tendsto (fun i => (r i:ℝ)/((Q i).card:ℝ)*d i) L (𝓝 0)) (D : ℝ) :
    Tendsto (fun i => overhead (Q i).card (r i) D (d i)) L (𝓝 0) := by
  have hx : Tendsto (fun i => Real.log (Q i).card / ((Q i).card:ℝ)) L (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.cast_size
  unfold Thin at ht
  simpa only [overhead,mul_add,mul_zero,zero_mul,add_zero] using
    (hx.const_mul 4).add ((ht.mul_const (4+6*D)).add hc)

variable [L.NeBot] [IsFiniteMeasure μ]

theorem moving_upper (h : Cloud L Q I μ C α B)
    (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (hl : ∀ᶠ i in L, (I i).card=b i)
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (hd : ∀ᶠ i in L, 0≤d i) (ht : Thin L Q r)
    (hc : Tendsto (fun i => (r i:ℝ)/((Q i).card:ℝ)*d i) L (𝓝 0))
    (hm : energy μ μ v + (∫ x, F x ∂μ) < M) :
    ∀ᶠ i in L, Ceiling (Q i).card (b i) (r i) (d i) (u i) (a i) (R i) M := by
  obtain ⟨D,-,hx⟩ := control h hu hv hs ha hf
  have hu' := (score_limit h hu hv hs ha hf).add (overhead_limit h ht hc D)
  rw [add_zero] at hu'
  filter_upwards [hx,hr,hs,hl,hd,h.size.eventually (eventually_ge_atTop 2),
    hu'.eventually_le_const hm] with i hi hr' hs' hl' hd' hn hf'
  exact ceiling_of_score hn (card_le_card hr') hs' hl' hi hd' hf'

theorem moving_lower (h : Cloud L Q I μ C α B)
    (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (hl : ∀ᶠ i in L, (I i).card=b i)
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (ht : ∀ᶠ i in L, 2 * cost (Q i).card (u i) (a i) (R i) (I i) ≤ r i) :
    ∃ E : ℝ, 0≤E ∧ ∀ M : ℝ, M < energy μ μ v + (∫ x, F x ∂μ) →
      ∀ᶠ i in L, Reaches (Q i).card (b i) (r i) E (u i) (a i) (R i) M := by
  obtain ⟨D,hD,hx⟩ := control h hu hv hs ha hf
  refine ⟨4+6*D,by linarith,fun M hm => ?_⟩
  have hy : Tendsto (fun i => Real.log 2/((Q i).card:ℝ)^2) L (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp h.cast_size).const_div_atTop _
  have hu' := (score_limit h hu hv hs ha hf).sub hy
  rw [sub_zero] at hu'
  filter_upwards [hx,hr,hs,hl,ht,h.size.eventually (eventually_ge_atTop 3),
    hu'.eventually_const_le hm] with i hi hr' hs' hl' ht' hn hf'
  exact reaches hn (card_le_card hr') hs' hl' hi ht' le_rfl hf'

end Fekete

end Directions
