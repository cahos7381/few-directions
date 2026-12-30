module

public import Addenda.Asymptotics.Power28Scaled

/-!
# A spatial exponent uniform in the full class below two
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {c α : ℝ} {k K : ℕ} {P : Finset ℂ}

def Spatial (P : Finset ℂ) (k K : ℕ) (α : ℝ) : Prop :=
  0 < K ∧ ∃ A, A ⊆ P ∧ k*A.card ≤ P.card ∧ Scaled P (P \ A) K α

theorem Spatial.mono (h : Spatial P k K α) {L : ℕ} (hl : K ≤ L) : Spatial P k L α := by
  obtain ⟨hk,A,ha,hb,hc⟩ := h
  exact ⟨hk.trans_le hl,A,ha,hb,hc.mono hl⟩

def SpatialLimit (c α : ℝ) : Prop :=
  ∀ S μ Λ R, Limit S μ Λ R c → (∀ i, Sample (S i) c) → ∃ K : ℕ, 0 < K ∧
    ∃ W : ℕ → Finset ℂ, (∀ i, W i ⊆ S i ∧ Scaled (S i) (W i) K α) ∧
      ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop, k*(S i \ W i).card ≤ (S i).card

theorem spatial_limit (hc : c < 2) : ∃ α : ℝ, 0 < α ∧ SpatialLimit c α := by
  obtain ⟨_,_,a,ρ,_,hp,hρ,_,hsc⟩ := uniform_scale hc
  let d := fullDepth a 1
  let D := loadCost d 0
  have hd : 0 < d := fullDepth_pos (by decide)
  have hD : 0 < D := by unfold D loadCost; positivity
  obtain ⟨α,hα,he⟩ := half_exp (pow_pos hp D) (pow_lt_one₀ hp.le hρ hD.ne')
  refine ⟨α,hα,?_⟩
  intro S μ Λ R h hf
  obtain ⟨L,htrim,hcut⟩ := hsc _ _ _ _ h hf
  exact ⟨waitLevel L,wait_pos L,fun i => passed (S i) ρ d L,
    fun i => ⟨sdiff_subset.trans (filter_subset _ _),scaled_pass hp hρ hd le_rfl hα he _ L⟩,
    passed_sparse htrim hcut⟩

theorem SpatialLimit.trim (hsp : SpatialLimit c α) (hc : c < 2) (hk : 0 < k) :
    ∃ K, Ultimately c (fun P => Spatial P k K α) := by
  apply tight_of_limits (Q := fun K P => Spatial P k K α) hc
    (fun _ _ _ hm h => h.mono hm)
  intro S μ Λ R h hf
  obtain ⟨K,hK,W,hw,he⟩ := hsp _ _ _ _ h hf
  refine ⟨K,?_⟩
  filter_upwards [he k hk] with i hi
  refine ⟨hK,S i \ W i,sdiff_subset,hi,?_⟩
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have hmem : x ∈ W i := of_not_not fun hh => hn (mem_sdiff.mpr ⟨hx,hh⟩)
  exact (hw i).2 x hmem

/-- For each direction ratio and tolerated loss a finite common coefficient
suffices for the pointwise and arbitrary-center bounds. Only the coefficient
and the sample threshold may depend on the loss. -/
theorem uniform_trim (hc : c < 2) :
    ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 0 < k → ∃ K : ℕ, 0 < K ∧ Ultimately c (fun P =>
      ∃ A, A ⊆ P ∧ k*A.card ≤ P.card ∧ Scaled P (P \ A) K α ∧
        Sift.Power P A (8*K*2^α) α) := by
  obtain ⟨α,hα,hp⟩ := spatial_limit hc
  refine ⟨α,hα,?_⟩
  intro k hk
  obtain ⟨K,N,hN⟩ := hp.trim hc hk
  refine ⟨K+1,Nat.zero_lt_succ _,N,?_⟩
  intro P hS hn
  obtain ⟨_,A,ha,hl,he⟩ := (hN P hS hn).mono (Nat.le_succ _)
  exact ⟨A,ha,hl,he,he.power⟩

end Directions.BandGap.Escape28.Power28

