module

public import Directions.Reduction.FeketeCut

/-!
# From zero level mass to inverse polynomial exchange bounds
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


open BandGap

theorem small_ratio {δ b : ℝ} (hn : 0<n) (hb : 0<b)
    (hδ : Real.log n / (n:ℝ) < δ/8) (hg : Real.log b / (n:ℝ) ≤ -δ/2) :
    b ≤ 1 / (n:ℝ) ^ 4 := by
  have hc : (0:ℝ)<n := by exact_mod_cast hn
  apply (Real.log_le_log_iff hb (by positivity)).mp
  rw [one_div, Real.log_inv,Real.log_pow]
  norm_num
  linarith only [(div_lt_iff₀ hc).mp hδ,(div_le_iff₀ hc).mp hg]

def Screened (n : ℕ) (v : ℂ) (w : ℂ → ℂ) (A S : Finset ℂ) (ε : ℝ) :=
  ∃ t r : Finset ℂ, ((t.card:ℝ)+r.card) ≤ ε*(n:ℝ) ∧
    ∀ x∈S, x∉t → ∀ y∈A \ S, y∉r → ratio v w S x y ≤ 1 / (n:ℝ)^4

variable [L.NeBot] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem screening (h : Cloud L Q I μ C α B)
    (k : Cloud L Q (fun i => R i \ I i) ν C α B) (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    {c : ℝ} (hx : ∀ x∈live μ, barrier μ v F x≤c)
    (hy : ∀ᵐ y ∂ν, c<barrier μ v F y) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, Screened (Q i).card (u i) (a i) (R i) (I i) ε := by
  have hb := barrier_continuous h hv hf
  have hp : 0<ε/2 := by positivity
  obtain ⟨δ,hd,hh⟩ := cut_columns k hb hy hp
  have ht : Tendsto (fun i => Real.log (Q i).card / ((Q i).card:ℝ)) L (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.cast_size
  filter_upwards [h.card_pos,hs,hh,cut_rows h hb hx hd hp,
    exchange_limit h hr hu hv hs ha (show 0<δ/2 by positivity),
    ht.eventually (gt_mem_nhds (show 0<δ/8 by positivity))] with i hi hc hj hk ht' hg
  refine ⟨(I i).filter fun x => c+δ≤barrier μ v F x,
    (R i \ I i).filter fun x => barrier μ v F x≤c+2*δ,by linarith only [hj,hk],?_⟩
  intro x hx' htx y hy' hry
  have hl : barrier μ v F x < c+δ := lt_of_not_ge fun he => htx (mem_filter.mpr ⟨hx',he⟩)
  have hm : c+2*δ < barrier μ v F y := lt_of_not_ge fun he => hry (mem_filter.mpr ⟨hy',he⟩)
  apply small_ratio (by exact_mod_cast hi) (hc.ratio_pos hx' hy') hg
  linarith only [hl,hm,(abs_lt.mp (ht' x hx' y hy')).2]

theorem screen_of_level (h : Cloud L Q I μ C α B)
    (k : Cloud L Q (fun i => R i \ I i) ν C α B) (hr : ∀ᶠ i in L, R i⊆Q i)
    (hu : Tendsto u L (𝓝 v)) (hv : v.im≠0)
    (hs : ∀ᶠ i in L, Chosen (u i) (a i) (R i) (I i))
    (ha : Tracks L R (fun i => logWeight (Q i) (a i)) F) (hf : Continuous F)
    (hp : μ≠0) (hz : ∀ c : ℝ, ν {y | barrier μ v F y=c}=0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, Screened (Q i).card (u i) (a i) (R i) (I i) ε := by
  obtain ⟨c,hx,hy⟩ := threshold h k hr hu hv hs ha hf hp
  refine screening h k hr hu hv hs ha hf hx ?_ he
  have hn : ∀ᵐ y ∂ν, barrier μ v F y≠c := ae_iff.mpr (by simpa using hz c)
  filter_upwards [live_ae ν,hn] with y hl hy'
  exact (hy y hl).lt_of_ne (Ne.symm hy')

end Fekete

end Directions
