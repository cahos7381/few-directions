/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichClass

/-!
# Stationary line bounds and physical finite plots
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

open MeasureTheory

def FiniteClasses (R : Relation) :=
  ∀ x y, Set.Finite {j | R x y j}

theorem FiniteClasses.near {R : Relation} (h : FiniteClasses R) (K : ℕ) :
    ∀ᶠ L in atTop, ¬remoteClass R K L 0 := by
  let V := ⋃ d ∈ (Tail.axis K : Set ℤ), {j | R 0 d j}
  have hv : V.Finite := (Tail.axis K).finite_toSet.biUnion (fun d _ => h 0 d)
  obtain ⟨L,hL⟩ := (hv.image Int.natAbs).bddAbove
  filter_upwards [eventually_ge_atTop L] with b hb hx
  obtain ⟨d,hd,e,he,hr⟩ := hx
  rw [zero_add,zero_add] at hr
  have hm : e ∈ V := Set.mem_iUnion₂.mpr ⟨d,hd,hr⟩
  have hn : e.natAbs ≤ L := hL (Set.mem_image_of_mem _ hm)
  apply he
  rw [Tail.axis,mem_Icc,←abs_le,←Int.natCast_natAbs]
  exact_mod_cast hn.trans hb

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem tight_classes {R : Ω → Relation}
    (hm : ∀ i j k, MeasurableSet {x | R x i j k})
    (hshift : ∀ t : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      ∀ᵐ x ∂μ, ∀ i j k, R (T x) i j k ↔ R x (t+i) (t+j) (t+k))
    (hf : ∀ᵐ x ∂μ, FiniteClasses (R x)) :
    ∀ᵐ x ∂μ, TightClasses (R x) := by
  unfold TightClasses
  apply ae_all_iff.mpr
  intro K
  let E := fun (L : ℕ) i => {x | remoteClass (R x) K L i}
  have h₁ (L : ℕ) : Rank.Stationary μ (E L) := by
    refine ⟨fun i => ?_,fun t => ?_⟩
    · simp only [E,remoteClass,Set.ofPred_exists,Set.ofPred_and]
      refine .iUnion fun d => (MeasurableSet.const _).inter (.iUnion fun e => ?_)
      exact (MeasurableSet.const _).inter (hm _ _ _)
    obtain ⟨T,hT,he⟩ := hshift t
    refine ⟨T,hT,?_⟩
    filter_upwards [he] with x hx i
    simp only [E,Set.mem_ofPred_eq,remoteClass,hx,add_assoc]
  have h₂ : Antitone (fun L => E L 0) := by
    intro a b hab x hx
    obtain ⟨d,hd,e,he,hr⟩ := hx
    exact ⟨d,hd,e,(fun hh => he (axis_sub hab hh)),hr⟩
  have h₃ : ∀ᵐ x ∂μ, ∀ᶠ L in atTop, x ∉ E L 0 := hf.mono fun _ h => h.near K
  filter_upwards [Rank.thin_ae h₁ h₂ h₃] with x hx q
  obtain ⟨L,hL⟩ := hx q
  refine ⟨L,?_⟩
  filter_upwards [hL] with n hn
  convert hn using 4
  congr 1

def common (g : ℤ → ℤ → ℤ) : Relation :=
  fun x y z => x ≠ y ∧ x ≠ z ∧ g x y = g x z

theorem Reads.trace (hr : Reads S Q F g) (hi : Injective F) : Trace (common g) S Q := by
  intro i j k h₁ h₂ h₃ h₄ h₅ he
  rw [hr h₁ h₂ h₄,hr h₁ h₃ h₅] at he
  exact ⟨h₄,h₅,hi he⟩

/-- All ordered pairs in a fixed window have a genuine label. Only exact
ratios in a prescribed finite list have to be avoided. -/
def Physical (g : ℤ → ℤ → ℤ) :=
  ∀ n L : ℕ, ∃ Q F, Set.InjOn Q (Tail.axis n) ∧ Reads (Tail.axis n) Q F g ∧
    Trace (common g) (Tail.axis n) Q ∧ Free ((Tail.axis n).image Q) (tests L)

theorem Physical.plots (h : Physical g) (ht : TightClasses (common g)) : Plots g := by
  intro K L
  filter_upwards [ht.lines K] with n hn
  obtain ⟨Q,F,hi,hr,hc,hf⟩ := h n L
  refine ⟨Q,F,_,hi,hr,hn (Subset.refl _) hi hc,?_,hf⟩
  have hs := Nat.mul_div_le n (K+1)
  rw [add_mul,one_mul] at hs
  exact lt_of_le_of_lt ((Nat.le_add_right ..).trans hs) (by omega)

end Directions.BandGap.Lift.Rich
