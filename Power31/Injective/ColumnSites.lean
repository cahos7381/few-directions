/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ColumnLink

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Second

namespace Column
variable {L : ℝ} {d m n K : ℕ} {t a b : ℤ}

theorem people_measurable (h : (system B).Stationary μ) (L : ℝ) (i : ℤ) :
    MeasurableSet {x : State B | i ∈ people x L} :=
  measurableSet_lt (continuous_abs.measurable.comp (velocity_measurable h i)) measurable_const

theorem link_measurable (h : (system B).Stationary μ) (L : ℝ) (i j : ℤ) :
    MeasurableSet {x : State B | link L x i j} :=
  (people_measurable h L i).inter ((people_measurable h L j).inter (h.measurable_swap _ _ _))

theorem separated_measurable (h : (system B).Stationary μ) (L : ℝ) (i j : ℤ) (K : ℕ) :
    MeasurableSet {x : State B | level K ≤ |scale L x i-scale L x j|} :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp
    (((velocity_measurable h i).div_const _).sub ((velocity_measurable h j).div_const _)))

theorem part_measurable (h : (system B).Stationary μ) (L : ℝ) (i : ℤ) :
    MeasurableSet (part L i : Set (State B)) := by
  unfold part
  rw [Set.ofPred_exists]
  exact .iUnion fun k => link_measurable h L i k

theorem count_measurable (h : (system B).Stationary μ) (L : ℝ) (m : ℕ) :
    Measurable fun x : State B => (parts L x m).card := by
  simp only [parts,Rank.badSet,card_filter]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (part_measurable h L i) measurable_const measurable_const

theorem unsafe_measurable (h : (system B).Stationary μ) (L : ℝ) (K : ℕ) (i : ℤ) :
    MeasurableSet (unsafeAt L K i : Set (State B)) := by
  change MeasurableSet ({x : State B | Safe L K x i}ᶜ)
  apply MeasurableSet.compl
  unfold Safe
  rw [Set.ofPred_forall]
  exact .iInter fun j => (link_measurable h L i j).imp
    ((MeasurableSet.const _).inter (separated_measurable h L i j K))

theorem part_stationary (h : (system B).Stationary μ) (L : ℝ) :
    Rank.Stationary μ (part L) := by
  refine ⟨part_measurable h L,fun t => ⟨_,h.space t,?_⟩⟩
  filter_upwards with x i
  rw [part_space,add_comm]

theorem unsafe_stationary (h : (system B).Stationary μ) (L : ℝ) (K : ℕ) :
    Rank.Stationary μ (unsafeAt L K) := by
  refine ⟨unsafe_measurable h L K,fun t => ⟨_,h.space t,?_⟩⟩
  filter_upwards with x i
  simp only [unsafeAt,Set.mem_ofPred_eq,safe_space,add_comm i t]

variable [IsFiniteMeasure μ]

theorem safe_thin (h : (system B).Stationary μ) (hi : ∀ᵐ x ∂μ, Intact x) (L : ℝ) :
    ∀ᵐ x ∂μ, Rank.Thin (unsafeAt L) x := by
  apply Rank.thin_ae (unsafe_stationary h L)
  · intro K n hn x hx h'
    exact hx (Safe.mono h' hn)
  filter_upwards [hi] with x hx
  filter_upwards [safe_eventually hx L 0] with K hK
  exact fun h' => h' hK

def Fraction (L : ℝ) (x : State B) :=
  ∃ γ : ℝ, Tendsto (fun n : ℕ => (2*(n:ℝ)+1)⁻¹*(parts L x n).card) atTop (𝓝 γ)

theorem fraction_ae (h : (system B).Stationary μ) (L : ℝ) : ∀ᵐ x ∂μ, Fraction L x := by
  let f : State B → ℝ := fun x => if x ∈ part L 0 then 1 else 0
  have hm : Measurable f :=
    Measurable.ite (part_measurable h L 0) measurable_const measurable_const
  have hb (x : State B) : |f x| ≤ 1 := by unfold f; split <;> norm_num
  have hp : (system B).space.Preserves μ := h.space
  filter_upwards [hp.limit hm hb] with x hx
  refine ⟨upper (system B).space.pos f x,?_⟩
  simpa only [Axis.avg,f,part_space,zero_add,parts,Rank.badSet,card_filter,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hx

structure Good (L : ℝ) (x : State B) : Prop where
  drawn : Drawn x
  safe : Rank.Thin (unsafeAt L) x
  freq : Frequent (part L) x
  fraction : Fraction L x

theorem good (h : (system B).Stationary μ)
    (hd : ∀ᵐ x ∂μ, Drawn x) (L : ℝ) : ∀ᵐ x ∂μ, Good L x := by
  filter_upwards [hd,safe_thin h (hd.mono fun _ hx => hx.toIntact) L,
    frequent (part_stationary h L),fraction_ae h L] with x hx hs hf ha
  exact ⟨hx,hs,hf,ha⟩

end Column
end Drawing
end Directions.BandGap.Lift.Rank.Wild
