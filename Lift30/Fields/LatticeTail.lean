/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticeFinite

public import Lift30.Fields.LatticeGap

/-!
# Simultaneous empirical windows

Only the finitely many places over the small rational primes and the finitely
many non-primary embeddings are joined by a finite union bound.
The joint integrality condition at all remaining places is used separately.
-/

@[expose] public section
noncomputable section
open Finset Filter WithZero
open scoped Classical

namespace Directions.LatticeGap

variable {I J W : Type*} {P : ℕ → Finset I} {q : ℕ}

def Tight [LinearOrder W] (P : ℕ → Finset I) (f : I → W) : Prop :=
  ∀ q : ℕ, ∃ R : W, ∀ᶠ T in atTop, q * ((P T).filter fun i => R < f i).card ≤ (P T).card

def Mostly (P : ℕ → Finset I) (q : ℕ) (r : I → Prop) : Prop :=
  ∀ᶠ T in atTop, ∃ Y ⊆ P T,
    q * (P T).card ≤ q * Y.card + (P T).card ∧ ∀ i ∈ Y, r i

theorem Mostly.mono {r s : I → Prop} (h : Mostly P q r) (hrs : ∀ i, r i → s i) :
    Mostly P q s := by
  filter_upwards [h] with T ht
  obtain ⟨Y,hY,hn,hy⟩ := ht
  exact ⟨Y,hY,hn,fun i hi => hrs i (hy i hi)⟩

theorem Mostly.and {r s : I → Prop} (hr : Mostly P (2*q) r) (hs : Mostly P (2*q) s) :
    Mostly P q (fun i => r i ∧ s i) := by
  filter_upwards [hr,hs] with T ht hu
  obtain ⟨X,hX,hx,hxr⟩ := ht
  obtain ⟨Y,hY,hy,hys⟩ := hu
  refine ⟨X ∩ Y,(inter_subset_left).trans hX,?_,
    fun i hi => ⟨hxr i (mem_inter.mp hi).1,hys i (mem_inter.mp hi).2⟩⟩
  have hc := card_le_card (union_subset hX hY)
  linarith only [hx,hy,Nat.mul_le_mul_left q hc,
    congrArg (fun a => q*a) (card_inter_add_card_union X Y)]

theorem Tight.bound [LinearOrder W] {f : I → W} (h : Tight P f) (q : ℕ) :
    ∃ R : W, Mostly P q (fun i => f i ≤ R) := by
  obtain ⟨R,hR⟩ := h q
  refine ⟨R,?_⟩
  filter_upwards [hR] with T ht
  refine ⟨(P T).filter (fun i => ¬ R < f i),filter_subset ..,?_,
    fun i hi => le_of_not_gt (mem_filter.mp hi).2⟩
  have he := card_filter_add_card_filter_not (s := P T) (fun i => R < f i)
  linarith only [ht,congrArg (fun a => q*a) he]

theorem Tight.family [LinearOrder W] [Nonempty W] (S : Finset J) (f : J → I → W)
    (h : ∀ j ∈ S, Tight P (f j)) (q : ℕ) :
    ∃ R : W, Mostly P q (fun i => ∀ j ∈ S, f j i ≤ R) := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    refine ⟨Classical.arbitrary W,?_⟩
    filter_upwards with T
    exact ⟨P T,Subset.refl _,Nat.le_add_right _ _,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨R,hR⟩ := (h a (mem_insert_self ..)).bound (2*q)
    obtain ⟨U,hU⟩ := ih (fun j hj => h j (mem_insert_of_mem hj)) (2*q)
    refine ⟨max R U,(hR.and hU).mono ?_⟩
    intro i hi j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hi.1.trans (le_max_left ..)
    exact (hi.2 j hj).trans (le_max_right ..)

variable {K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}
  {N : ℕ} {Q : I → K × K}

def FiniteTight (P : ℕ → Finset I) (Q : I → K × K) (N : ℕ) : Prop :=
  ∀ v ∈ small K N, Tight P (fun i => max (v.valuation K (Q i).1) (v.valuation K (Q i).2))

def ArchTight (P : ℕ → Finset I) (Q : I → K × K) (σ : K →ₐ[ℚ] ℝ) : Prop :=
  ∀ τ ∈ others σ, Tight P (fun i => max ‖τ (Q i).1‖ ‖τ (Q i).2‖)

def Exterior (N : ℕ) (z : K × K) : Prop := Outside N z.1 ∧ Outside N z.2

def Window (σ : K →ₐ[ℚ] ℝ) (D : ℕ) (B : ℝ) (z : K × K) : Prop :=
  Controlled σ D B z.1 ∧ Controlled σ D B z.2

private theorem exp_bound (R : WithZero (Multiplicative ℤ)) : R ≤ exp (R.log.toNat : ℤ) := by
  by_cases h : R = 0
  · rw [h]
    exact zero_le
  exact (exp_log h).symm.le.trans (exp_le_exp.mpr (Int.self_le_toNat _))

theorem window_mostly (hf : FiniteTight P Q N) (ha : ArchTight P Q σ) (q : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : ℝ, 0 ≤ B ∧
      Mostly P q (fun i => Exterior N (Q i) → Window σ D B (Q i)) := by
  obtain ⟨R,hR⟩ := Tight.family (small K N)
    (fun v i => max (v.valuation K (Q i).1) (v.valuation K (Q i).2)) hf (2*q)
  obtain ⟨U,hU⟩ := Tight.family (others σ)
    (fun τ i => max ‖τ (Q i).1‖ ‖τ (Q i).2‖) ha (2*q)
  refine ⟨N.factorial^R.log.toNat,pow_pos (Nat.factorial_pos N) _,max U 0,le_max_right ..,
    (hR.and hU).mono ?_⟩
  intro i hi he
  refine ⟨⟨clear_of_bounded he.1 ?_,?_⟩,⟨clear_of_bounded he.2 ?_,?_⟩⟩
  · intro v hv
    exact ((max_le_iff.mp (hi.1 v hv)).1).trans (exp_bound _)
  · intro τ hτ
    exact ((max_le_iff.mp (hi.2 τ hτ)).1).trans (le_max_left ..)
  · intro v hv
    exact ((max_le_iff.mp (hi.1 v hv)).2).trans (exp_bound _)
  intro τ hτ
  exact ((max_le_iff.mp (hi.2 τ hτ)).2).trans (le_max_left ..)

theorem window_fraction (hf : FiniteTight P Q N) (ha : ArchTight P Q σ) (q : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ T in atTop, ∀ Y ⊆ P T, (P T).card ≤ q * Y.card →
        (∀ i ∈ Y, Exterior N (Q i)) →
        ∃ Z ⊆ Y, (P T).card ≤ (2*q)*Z.card ∧ ∀ i ∈ Z, Window σ D B (Q i) := by
  obtain ⟨D,hD,B,hB,hm⟩ := window_mostly hf ha (2*q)
  refine ⟨D,hD,B,hB,?_⟩
  filter_upwards [hm] with T ht Y hY hn hy
  obtain ⟨X,hX,hx,hw⟩ := ht
  refine ⟨X ∩ Y,inter_subset_right,?_,
    fun i hi => hw i (mem_inter.mp hi).1 (hy i (mem_inter.mp hi).2)⟩
  have hc := card_le_card (union_subset hX hY)
  linarith only [hn,hx,Nat.mul_le_mul_left q hc,
    congrArg (fun a => q*a) (card_inter_add_card_union X Y)]

end Directions.LatticeGap
