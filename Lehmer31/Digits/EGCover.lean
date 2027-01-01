/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.EGInterpolate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

namespace Alphabet
open Complex
variable {L : Type*} [Field L] [Algebra ℚ L] {a b α : L} {K m k : ℕ}

open Metric
variable {σ : Fin m → (L →ₐ[ℚ] ℂ)} {R : ℝ}

def neighbourhood (σ : Fin m → (L →ₐ[ℚ] ℂ)) (α : L) (R : ℝ) (K : ℕ) :=
  ⋃ a∈box K α m, ⋃ b∈box K α m, Set.univ.pi (fun i => ball (place σ a b i) R)

theorem neighbourhood_mem {z : Fin m → ℂ} :
    z∈neighbourhood σ α R K ↔ ∃ a∈box K α m, ∃ b∈box K α m, ∀ i, ‖z i-place σ a b i‖ < R := by
  simp only [neighbourhood,Set.mem_iUnion,Set.mem_pi,Set.mem_univ,forall_const,exists_prop,mem_ball,dist_eq_norm]

theorem neighbourhood_open (σ : Fin m → (L →ₐ[ℚ] ℂ)) (α : L) (R : ℝ) (K : ℕ) :
    IsOpen (neighbourhood σ α R K) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_ball)

theorem neighbourhood_mono (hk : K≤k) : neighbourhood σ α R K ⊆ neighbourhood σ α R k := by
  intro z hz
  obtain ⟨a,ha,b,hb,he⟩ := neighbourhood_mem.mp hz
  exact neighbourhood_mem.mpr ⟨_,box_mono hk ha,_,box_mono hk hb,he⟩

/-- After dilation in each coordinate by the corresponding conjugate
raised to power n, each point returns to the original product of discs
after translation by a pair of digit sums. -/
def Covers (σ : Fin m → (L →ₐ[ℚ] ℂ)) (α : L) (R : ℝ) (K n : ℕ) :=
  ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ ‖step σ α i‖^n * R) →
    ∃ a∈box K α n, ∃ b∈box K α n, ∀ i, ‖z i-place σ a b i‖ ≤ R

/-- One fixed finite alphabet suffices for the whole compact region. -/
theorem covers_block (hs : Function.Injective (step σ α)) :
    ∃ K : ℕ, Covers σ α (radius (step σ α)) K m := by
  let V := step σ α
  let U := neighbourhood σ α (radius V)
  let S := Set.univ.pi (fun i => closedBall (0:ℂ) (‖V i‖^m*radius V))
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_closedBall ..)
  have hu : S ⊆ ⋃ K, U K := by
    intro z _
    obtain ⟨K,h⟩ := approximate hs z
    exact Set.mem_iUnion.mpr ⟨K,neighbourhood_mem.mpr h⟩
  obtain ⟨K,hK⟩ := hS.elim_directed_cover U (fun i => neighbourhood_open σ α (radius V) i) hu
    (fun i j => ⟨max i j,neighbourhood_mono (le_max_left ..),neighbourhood_mono (le_max_right ..)⟩)
  refine ⟨K,?_⟩
  intro z hz
  have hm : z∈S := Set.mem_pi.mpr (fun i _ => by simpa [V] using hz i)
  obtain ⟨a,ha,b,hb,he⟩ := neighbourhood_mem.mp (hK hm)
  exact ⟨a,ha,b,hb,fun i => (he i).le⟩

theorem Covers.zero (σ : Fin m → (L →ₐ[ℚ] ℂ)) (α : L) (R : ℝ) (K : ℕ) :
    Covers σ α R K 0 := by
  intro z hz
  exact ⟨0,mem_singleton_self _,0,mem_singleton_self _,fun i => by simpa [place] using hz i⟩

theorem Covers.add (hu : ∀ i, step σ α i≠0)
    (h : Covers σ α R K n) (g : Covers σ α R K k) : Covers σ α R K (k+n) := by
  intro z hz
  let T := step σ α
  let w := fun i => z i / T i^k
  have hw (i : Fin m) : ‖w i‖ ≤ ‖T i‖^n * R := by
    rw [show w i=z i/T i^k from rfl,norm_div,norm_pow,
      div_le_iff₀ (pow_pos (norm_pos_iff.mpr (hu i)) _)]
    have ht := hz i
    rw [pow_add] at ht
    exact ht.trans_eq (by unfold T;ring)
  obtain ⟨a,ha,b,hb,h'⟩ := h w hw
  let y := fun i => z i-T i^k*place σ a b i
  have hy (i : Fin m) : ‖y i‖ ≤ ‖T i‖^k * R := by
    have he : y i=T i^k*(w i-place σ a b i) := by
      unfold y w
      rw [mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ (hu i))]
    rw [he,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (h' i) (by positivity)
  obtain ⟨c,hc,d,hd,g'⟩ := g y hy
  refine ⟨_,box_join hc ha,_,box_join hd hb,?_⟩
  intro i
  rw [place_add,add_comm,←sub_sub]
  exact g' i

theorem Covers.mul (hu : ∀ i, step σ α i≠0) (h : Covers σ α R K m)
    (n : ℕ) : Covers σ α R K (n*m) := by
  induction n with
  | zero => rw [Nat.zero_mul];exact Covers.zero σ α R K
  | succ n ih => rw [Nat.succ_mul];exact h.add hu ih

end Alphabet

end MeasureGrowth


end Directions.Critical
