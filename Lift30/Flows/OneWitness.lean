module

public import Lift30.Flows.InterpolatedMean
public import Lift30.Thresholds.WindowBounds

/-! # A single labelled witness against every quadratic limit

The chosen label depends only on the time data. Its normalized error
against any quadratic plus a fixed multiple of the total normalized
error cannot be smaller than one quarter. -/

@[expose] public section

noncomputable section
namespace Lift30

variable {J : Type*} {τ d : J → ℝ} {W : Set J}
    {R β γ : ℝ} {L S T U : Finset J}

def SeparatedBlocks (τ : J → ℝ) (L : Finset J) (R β γ : ℝ) : Prop :=
  ∃ S T U : Finset J, S ⊆ L ∧ T ⊆ L ∧ U ⊆ L ∧
    β*R ≤ (S.card:ℝ) ∧ β*R ≤ (T.card:ℝ) ∧ β*R ≤ (U.card:ℝ) ∧
    ∀ i ∈ S, ∀ j ∈ T, ∀ k ∈ U,
      γ ≤ |τ i/R-τ j/R| ∧ γ ≤ |τ i/R-τ k/R| ∧ γ ≤ |τ j/R-τ k/R|

def timeError (τ d : J → ℝ) (L : Finset J) (R : ℝ) (Q : ℝ → ℝ) : ℝ :=
  (∑ i ∈ L, |d i-Q (τ i/R)|)/R

def SingleWitness (τ d : J → ℝ) (W : Set J) (L : Finset J)
    (R β γ : ℝ) (k : J) : Prop :=
  k ∈ W ∧ |τ k| ≤ R ∧
    ∀ Q, ClockQuadratic Q → 1/4 ≤
      |d k-Q (τ k/R)| + 12/(γ^2*β)*timeError τ d L R Q

private theorem block_nonempty (hβ : 0 < β) (hR : 0 < R)
    (hs : β*R ≤ (S.card:ℝ)) : S.Nonempty :=
  Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hβ hR).trans_le hs))

private theorem block_mean_bound (hβ : 0 < β) (hR : 0 < R)
    (hs : S ⊆ L) (hsize : β*R ≤ (S.card:ℝ)) (τ d : J → ℝ) (Q : ℝ → ℝ) :
    labelMean S (fun i => |d i-Q (τ i/R)|) ≤ timeError τ d L R Q / β := by
  unfold labelMean timeError
  rw [div_div,mul_comm R β]
  exact div_le_div₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
    (mul_pos hβ hR) hsize

/-- The quantifier on the selected label precedes the quantifier on Q. -/
theorem WindowWitness.single (hw : WindowWitness τ d W R)
    (hL : ∀ i, i ∈ L ↔ i ∈ W ∧ |τ i| ≤ R)
    (hR : 0 < R) (hβ : 0 < β) (hγ : 0 < γ)
    (hblocks : SeparatedBlocks τ L R β γ) :
    ∃ k, SingleWitness τ d W L R β γ k := by
  obtain ⟨S,T,U,hS,hT,hU,hs,ht,hu,hsep⟩ := hblocks
  let t := fun i => τ i/R
  let P := predictedQuad S T U t d
  obtain ⟨k,hk,hτ,hw'⟩ := hw P (predictedQuad_quadratic _ _ _ _ _)
  refine ⟨k,hk,hτ,?_⟩
  intro Q hQ
  have hb : ∀ i, |τ i| ≤ R → |t i| ≤ 1 := by
    intro i hi
    unfold t
    rw [abs_div,abs_of_pos hR]
    exact (div_le_one hR).mpr hi
  have hp : |P (t k)-Q (t k)| ≤ 12/(γ^2*β)*timeError τ d L R Q := by
    apply (predictedQuad_bound hγ (hb k hτ) (block_nonempty hβ hR hs)
      (block_nonempty hβ hR ht) (block_nonempty hβ hR hu) _ hQ).trans
    · have hsum := add_le_add
        (add_le_add (block_mean_bound hβ hR hS hs τ d Q) (block_mean_bound hβ hR hT ht τ d Q))
        (block_mean_bound hβ hR hU hu τ d Q)
      apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4/γ^2)).trans
      exact le_of_eq (by ring)
    · intro i hi j hj l hl
      exact ⟨hb i ((hL i).mp (hS hi)).2,hb j ((hL j).mp (hT hj)).2,
        hb l ((hL l).mp (hU hl)).2,hsep i hi j hj l hl⟩
  have htri := abs_sub_le (d k) (Q (t k)) (P (t k))
  rw [abs_sub_comm (Q (t k)) (P (t k))] at htri
  exact hw'.trans (htri.trans (add_le_add le_rfl hp))

/-- A convenient finite contradiction form. The first term comes from
the selected spatial window, the second from the typical label average. -/
theorem SingleWitness.not_both_small {k : J} (hw : SingleWitness τ d W L R β γ k)
    {Q : ℝ → ℝ} (hQ : ClockQuadratic Q)
    (hpoint : |d k-Q (τ k/R)| < 1/8)
    (hmean : 12/(γ^2*β)*timeError τ d L R Q < 1/8) : False := by
  linarith only [hw.2.2 Q hQ,hpoint,hmean]

variable {I : Type*} {v u A B : I → ℝ} {E : I → I → J → Prop}
    {w : Fin 6 → ℝ} {h g η ρ M : ℝ}

/-- Data available after choosing a single witness from the clock.
The spatial center Z is still arbitrary at this point. -/
def WindowObstruction (v u : I → ℝ) (τ : J → ℝ) (E : I → I → J → Prop)
    (W : Set J) (w : Fin 6 → ℝ) (h g ρ : ℝ) (L : Finset J) (R β γ H : ℝ) : Prop :=
  ∃ c : J → ℝ, ∃ k : J,
    HeavyBound τ c W R 1 ∧ HeavyBound τ c W (windowScale g*R) H ∧
    SingleWitness τ c W L R β γ k ∧
    ∀ Z, RichBoxes v u w h g ρ Z R →
      RichBoxes v u w h g ρ (Z-h*(windowScale g*R)) (windowScale g*R) →
      ∃ a b : I → ℝ, Tangent v (fun j => τ j/R) E a b c ∧
        ∀ i, |u i-Z| ≤ 13*R → MarkBound a b (windowCost g*H) i

theorem TangentSupply.obstruction (D : TangentSupply v u τ E W w h g η ρ M)
    (p : I) (hd : Tangent v τ E A B d)
    (hactive : ∀ k, ∃ i j, i ≠ j ∧ E i j k)
    (hn : Nonquadratic τ d Set.univ) :
    ∃ H R₀ : ℝ, 1 ≤ H ∧ M ≤ R₀ ∧ ∀ R > R₀, ∀ L : Finset J,
      (∀ i, i ∈ L ↔ i ∈ W ∧ |τ i| ≤ R) →
      ∀ β γ, 0 < β → 0 < γ → SeparatedBlocks τ L R β γ →
      WindowObstruction v u τ E W w h g ρ L R β γ H := by
  obtain ⟨H,R₀,hH,hM,h⟩ := D.normalize p hd hactive hn (windowScale g)
  refine ⟨H,R₀,hH,hM,?_⟩
  intro R hR L hL β γ hβ hγ hsep
  have hM' := hM.trans_lt hR
  have hR₀ := D.threshold.trans_lt hM'
  obtain ⟨P,e,U,V,_,hUV,hsmall,hbig,hdef⟩ := h R hR.le
  obtain ⟨k,hk⟩ := hdef.single hL hR₀ hβ hγ hsep
  exact ⟨fitResidual τ d P e,k,hsmall,hbig,hk,
    fun _ hbox hwide => D.bounded_window hUV hM' (zero_le_one.trans hH) hbig hbox hwide⟩

end Lift30
