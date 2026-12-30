module

public import Lift30.Flows.MarkFrame
public import Lift30.Flows.BoxSupply

/-! # Labelled tangent equations and uniform counting data

Actual exchange labels, rather than their possibly coincident real times,
index the perturbation. The structural counting hypotheses imply those
used for finite generation of the real time field. -/

@[expose] public section

noncomputable section
namespace Lift30

variable {I J : Type*}

/-- The homogeneous first variation of the labelled secant equations. -/
def Tangent (v : I → ℝ) (τ : J → ℝ) (E : I → I → J → Prop)
    (A B : I → ℝ) (d : J → ℝ) : Prop :=
  ∀ i j k, E i j k → B i-B j-τ k*(A i-A j) = (v i-v j)*d k

def HeavyBound (τ d : J → ℝ) (W : Set J) (R H : ℝ) : Prop :=
  ∀ k ∈ W, |τ k| ≤ R → |d k| ≤ H

def labelWindow (τ : J → ℝ) (W : Set J) (R : ℝ) : Set J :=
  {k | k ∈ W ∧ |τ k| ≤ R}

def shrinkFactor (g : ℝ) : ℝ := 1-g/32

def growthFactor (g η : ℝ) : ℝ := 1+4*targetCost g/η

/-- The input from the simultaneous rank laws. Sparsity is measured by
the number of exceptional matchings, not by the number of real values. -/
structure TangentSupply (v u : I → ℝ) (τ : J → ℝ) (E : I → I → J → Prop)
    (W : Set J) (w : Fin 6 → ℝ) (h g η ρ M : ℝ) : Prop where
  centers : SixCenters h g w
  speeds : Function.Injective v
  bounded : ∀ i, |v i| ≤ 1
  matching : ∀ i j k l, E i j l → E i k l → j = k
  secant : ∀ i j k, E i j k → u i-u j = τ k*(v i-v j)
  active : ∀ k ∈ W, ∃ i j, i ≠ j ∧ E i j k
  finite : ∀ R, (labelWindow τ W R).Finite
  threshold : 0 ≤ M
  gap : 0 < η
  sparse : ∀ R, M < R → ∃ L : Finset J, 16*(L.card : ℝ) < ρ*R ∧
    ∀ i j, i ≠ j → |secTime v u i j| < R →
      (∃ k ∈ W, E i j k) ∨ ∃ k ∈ L, E i j k
  meeting : ∀ k ∈ W, M < |τ k| → ∃ p q, η ≤ |v p-v q| ∧ E p q k ∧
    RichBoxes v u w h g ρ (u p - τ k*v p) (τ k)
  centered : ∀ T, M < T → RichBoxes v u w h g ρ (-h*T) T

variable {v u A B : I → ℝ} {τ d : J → ℝ} {E : I → I → J → Prop} {W : Set J}
    {w : Fin 6 → ℝ} {h g η ρ M H t Z R : ℝ} {p q r : I} {k : J}

theorem shrink_lt {g : ℝ} (hg : 0 < g) : shrinkFactor g < 1 := by
  unfold shrinkFactor; linarith

theorem shrink_pos {g : ℝ} (hg : g ≤ 1) : 0 < shrinkFactor g := by
  unfold shrinkFactor; linarith

theorem growth_ge_one (hg : 0 < g) (hη : 0 < η) : 1 ≤ growthFactor g η := by
  have := targetCost_pos hg
  unfold growthFactor
  exact le_add_of_nonneg_right (by positivity)

theorem FrameWindow.bound (hg : 0 < g) (ht : t ≠ 0) (hf : FrameWindow v u g t p q) :
    |secTime v u p q| ≤ shrinkFactor g * |t| := by
  have hpos : 0 < secTime v u p q / t := by linarith only [hg,hf.2.1]
  have h₁ : |secTime v u p q/t| ≤ shrinkFactor g := by
    rw [abs_of_pos hpos]
    exact hf.2.2.le
  rw [abs_div] at h₁
  exact (div_le_iff₀ (abs_pos.mpr ht)).mp h₁

theorem Tangent.gauge (hd : Tangent v τ E A B d)
    (hs : ∀ i j k, E i j k → u i-u j = τ k*(v i-v j)) (p q : I) :
    Tangent v τ E (gaugeA v A p q) (gaugeB v u A B p q) d := by
  intro i j k he
  have h := congrArg (fun z => (A q-A p)/(v q-v p)*z) (hs i j k he)
  unfold gaugeA gaugeB
  linarith only [h,hd i j k he]

theorem Tangent.residual (hd : Tangent v τ E A B d)
    (hs : ∀ i j k, E i j k → u i-u j = τ k*(v i-v j)) (a b c : ℝ) :
    Tangent v τ E (fun i => A i + b*v i + c*u i) (fun i => B i-a*v i)
      (fun k => d k - (a+b*τ k+c*(τ k)^2)) := by
  intro i j k he
  have h := congrArg (fun z => c*τ k*z) (hs i j k he)
  linarith only [h,hd i j k he]

theorem Tangent.edge (hd : Tangent v τ E A B d) (ht : t ≠ 0)
    (he : E p q k) (hs : secTime v u p q = τ k) (Z : ℝ) :
    markEdge v (display u Z t) (fun i => t*A i) B p q = (v p-v q)*d k := by
  unfold markEdge
  rw [display_sec,hs,← mul_sub,← mul_assoc,div_mul_cancel₀ _ ht]
  exact hd p q k he

namespace TangentSupply

variable (D : TangentSupply v u τ E W w h g η ρ M)
include D

theorem at_edge (hpq : p ≠ q) (he : E p q k) :
    secTime v u p q = τ k :=
  (div_eq_iff (sub_ne_zero.mpr (D.speeds.ne hpq))).mpr (D.secant p q k he)

theorem speeds_bound (p q : I) : |v p-v q| ≤ 2 := by
  linarith only [abs_sub (v p) (v q),D.bounded p,D.bounded q]

theorem boxes : BoxSupply v u E (τ '' W) w h g ρ M := by
  refine ⟨D.centers,D.speeds,D.bounded,D.matching,?_,?_,D.threshold,?_,?_,D.centered⟩
  · rintro _ ⟨k,hk,rfl⟩
    obtain ⟨i,j,hij,he⟩ := D.active k hk
    exact ⟨i,j,hij,D.at_edge hij he⟩
  · intro R
    apply ((D.finite R).image τ).subset
    rintro s ⟨⟨k,hk,rfl⟩,ht⟩
    exact ⟨k,⟨hk,ht⟩,rfl⟩
  · intro R hR
    obtain ⟨L,hL,hclock⟩ := D.sparse R hR
    refine ⟨L,by linarith only [hL,Nat.cast_nonneg (α:=ℝ) L.card],?_⟩
    intro i j hne hs
    rcases hclock i j hne hs with ⟨k,hk,he⟩ | hlight
    · exact .inl ⟨k,hk,(D.at_edge hne he).symm⟩
    exact .inr hlight
  · rintro _ ⟨k,hk,rfl⟩ ht
    obtain ⟨p,q,hgap,he,hbox⟩ := D.meeting k hk ht
    have hne : p ≠ q := by
      intro h
      have h₀ := D.gap.trans_le hgap
      simp [h] at h₀
    exact ⟨p,q,hne,D.at_edge hne he,hbox⟩

end TangentSupply

end Lift30
