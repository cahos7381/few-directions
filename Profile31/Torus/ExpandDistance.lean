/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandResidue

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Expand
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

def row {α : Type*} (f : Fin n × α → Bool) (j : Fin n) : α → Bool := fun x => f (j,x)

private def diff (q : Fin d → ℂ) (f g : Index d n → Bool) (j : ℕ) : ℂ :=
  if hj : j < n then layer q (row f ⟨j,hj⟩) - layer q (row g ⟨j,hj⟩) else 0

private theorem diff_fin (q : Fin d → ℂ) (f g : Index d n → Bool) (j : Fin n) :
    diff q f g j = layer q (row f j) - layer q (row g j) := by
  simp [diff, j.isLt]

private theorem sum_diff {f g : Index d n → Bool}
    (h : encode (vector q u) f = encode (vector q u) g) :
    (∑ j ∈ range n, u^j * diff q f g j) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  simp_rw [diff_fin, mul_sub, sum_sub_distrib]
  rw [encode_layers,encode_layers] at h
  exact sub_eq_zero.mpr h

theorem hamming_le [Fintype ι] {α : Type*} [DecidableEq α] (f g : ι → α) :
    hamming f g ≤ Fintype.card ι := card_filter_le _ _ |>.trans_eq card_univ

private theorem layer_cost {ζ : ℂ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (f g : Index d n → Bool) (j : Fin n) :
    (∑ b : Axis d n, ‖diff (node ζ b) f g j‖^2) =
      (n:ℝ)^d * hamming (row f j) (row g j) := by
  simp_rw [diff_fin]
  exact mean_square hn hζ _ _

/-- Once higher layers agree, two encodings of the same value differ at the current
layer on at most 1/32 of the coefficient positions. -/
theorem close (he : Expansion q u) {f g : Index d n → Bool}
    (h : encode (vector q u) f = encode (vector q u) g) (j : Fin n)
    (hh : ∀ i : Fin n, j < i → row f i = row g i) :
    32 * hamming (row f j) (row g j) ≤ n^d := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  let ζ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  choose z hz hspec using fun b : Axis d n =>
    specialize (n:=n) he (node ζ b) (node_norm hn hζ b)
  let P := fun b : Axis d n => diff (node ζ b) f g
  have hcost (i : Fin n) : (∑ b, ‖P b i‖^2) =
      (n:ℝ)^d * hamming (row f i) (row g i) := layer_cost hn hζ f g i
  have hp : ∀ i, i < n → (∑ b, ‖P b i‖^2) ≤ (n:ℝ)^d * (n:ℝ)^d := by
    intro i hi
    rw [hcost ⟨i,hi⟩]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hu := hamming_le (row f ⟨i,hi⟩) (row g ⟨i,hi⟩)
    rw [show Fintype.card (Axis d n) = n^d by simp [Axis]] at hu
    exact_mod_cast hu
  have ht : ∀ b i, (j:ℕ) < i → i < n → P b i = 0 := by
    intro b i hij hi
    change diff (node ζ b) f g (⟨i,hi⟩ : Fin n) = 0
    rw [diff_fin,hh ⟨i,hi⟩ hij,sub_self]
  have hx := highest hz (by positivity) hp (fun b => sum_diff (hspec b f g h)) j.isLt ht
  rw [hcost j, mul_left_comm] at hx
  exact_mod_cast (le_of_mul_le_mul_left hx (by positivity))

end Expand

end ComplexGap


end Directions.Critical
