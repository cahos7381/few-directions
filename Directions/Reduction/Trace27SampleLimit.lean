module

public import Directions.Reduction.Trace27Proportions

/-!
# Fixed positive-mass windows in a sequence of finite non-principal samples
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Filter
open scoped Topology Classical

variable {P : ℕ → Finset ℂ} {o : ℂ} {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ}
    {s b r w D : ℝ} {X Y : Set ℝ} {q L J : ℕ}

structure Sequence (P : ℕ → Finset ℂ) : Prop where
  size : Tendsto (fun i => (P i).card) atTop atTop
  sample : ∀ᶠ i in atTop, GeneralSample (P i) 0

theorem Sequence.large (hs : Sequence P) (N : ℕ) :
    ∀ᶠ i in atTop, GeneralSample (P i) N ∧ 0 < (P i).card := by
  filter_upwards [hs.sample,hs.size.eventually (eventually_ge_atTop N),
    hs.size.eventually (eventually_gt_atTop 0)] with i hg hn hp
  exact ⟨⟨hg.regular,hn,hg.few,hg.thin⟩,hp⟩

def LabelUpper (P : ℕ → Finset ℂ) (Λ : Measure ℝ) : Prop :=
  ∀ s w : ℝ, 0 < w →
    Upper (fun i => fraction (closedLabels (P i) s w).card (P i).card)
      (Λ.real (Set.Icc (s-w) (s+w)))

def BandLimit (P : ℕ → Finset ℂ) (o : ℂ) (ρ : Measure (ℝ × ℝ)) : Prop :=
  ∀ s b r : ℝ, 0 < r → ∀ X : Set ℝ, Horizon X →
    Tendsto (fun i => fraction (team (P i) o s b r X).card (P i).card) atTop
      (𝓝 (ρ.real (band s b r X)))

def InternalUpper (P : ℕ → Finset ℂ) (o : ℂ) (ρ : Measure (ℝ × ℝ)) : Prop :=
  ∀ s b r w : ℝ, 0 < r → 0 < w → ∀ X : Set ℝ, Horizon X →
    Upper (fun i => fractionSq
      (internal (team (P i) o s b r X) o s w).card (P i).card)
      ((ρ.prod ρ).real ((band s b r X ×ˢ band s b r X) ∩ stripDirections s w))

theorem BandLimit.both_limit (ht : BandLimit P o ρ)
    (s b : ℝ) (hr : 0 < r) (hx : Horizon X) (hy : Horizon Y) (hg : Apart X Y) :
    Tendsto (fun i => fraction (both (P i) o s b r X Y).card (P i).card) atTop
      (𝓝 (ρ.real (band s b r X) + ρ.real (band s b r Y))) := by
  apply ((ht s b r hr X hx).add (ht s b r hr Y hy)).congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [both_card _ _ _ _ _ hg,fraction,fraction,fraction,Nat.cast_add,add_div]

theorem closed_in_wide (s : ℝ) (hw : 0 < w) :
    Set.Icc (s-w) (s+w) ⊆ Set.Ioc (s-2*w) (s+2*w) := by
  intro u hu
  exact ⟨by linarith only [hu.1,hw],by linarith only [hu.2,hw]⟩

theorem large_teams [IsFiniteMeasure Λ] (hs : Sequence P) (ht : BandLimit P o ρ)
    (hl : LabelUpper P Λ) (hj : D < J)
    (he : ∀ h : ℕ, 0 < h → ∃ N : ℕ, OrderedEstimate J q L h N)
    (hr : 0 < r) (hw : 0 < w) (hx : Horizon X) (hy : Horizon Y) (hg : Apart X Y)
    (hc : band s b r X ×ˢ band s b r Y ⊆ stripDirections s w)
    (hd : Λ.real (Set.Ioc (s-2*w) (s+2*w)) ≤
      D*(ρ.real (band s b r X) + ρ.real (band s b r Y)))
    (hp : 0 < ρ.real (band s b r X) + ρ.real (band s b r Y)) :
    ∀ᶠ i in atTop,
      q*((team (P i) o s b r X).card*(team (P i) o s b r Y).card) <
      (both (P i) o s b r X Y).card^2 + q*L*
      ((internal (team (P i) o s b r X) o s w).card+(both (P i) o s b r X Y).card) := by
  have hu := ht.both_limit s b hr hx hy hg
  obtain ⟨h,hh,hlim⟩ := threshold hu hp
  obtain ⟨N,hN⟩ := he h hh
  have hi := (measureReal_mono (μ := Λ) (closed_in_wide s hw)).trans hd
  have hv := (hl s w hw).compare (hu.const_mul (J:ℝ))
    (hi.trans_lt (mul_lt_mul_of_pos_right hj hp))
  filter_upwards [hs.large N,hlim,hv] with i hi' ht' hv'
  apply teams hN hi'.1 hx hy hg hw hc ((fraction_order hi'.2).mp hv'.le)
  apply (fraction_order hi'.2).mp
  rw [fraction,div_self (by exact_mod_cast hi'.2.ne')]
  exact ht'

theorem plane_screen [IsFiniteMeasure Λ] (hs : Sequence P) (ht : BandLimit P o ρ)
    (he : InternalUpper P o ρ) (hl : LabelUpper P Λ) : PlaneScreen ρ Λ := by
  intro D _ q hq
  obtain ⟨J,hj⟩ := exists_nat_gt D
  obtain ⟨L,_,hL⟩ := ordered_estimate J q
  refine ⟨L,Nat.cast_nonneg _,?_⟩
  intro s b r w X Y hr hw hx hy hg hc hd
  by_cases hp : 0 < ρ.real (band s b r X) + ρ.real (band s b r Y)
  · have hlim := large_teams hs ht hl hj hL hr hw hx hy hg hc hd hp
    apply normalized_limit (ht _ _ _ hr _ hx) (ht _ _ _ hr _ hy)
      (ht.both_limit _ _ hr hx hy hg) (he _ _ _ _ hr hw _ hx) hs.size hq
    filter_upwards [hlim] with i hi
    exact ⟨Finset.card_le_card (both_subset ..),hi⟩
  · have hm : 0 ≤ ρ.real (band s b r Y) := measureReal_nonneg
    have hx' : ρ.real (band s b r X) = 0 :=
      le_antisymm (by linarith only [not_lt.mp hp,hm]) measureReal_nonneg
    rw [hx',zero_mul]
    exact add_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)

end SampleScreen

end Trace
end Directions
