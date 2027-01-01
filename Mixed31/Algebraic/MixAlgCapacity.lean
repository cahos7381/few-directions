/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgDeck

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Logarithmic capacity with a common algebraic multiplier. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Shape
variable {D j f w : ℕ} {Q : Fin D → ℂˣ} {T E : Finset ℂ} {a y : ℂ} {κ : ℝ}

variable (F : Data S Q r) (B : Shift u f F.w w)
variable {M : ℕ} {α V J : ℝ}

theorem blocks (hx : x∈levels Q m) (hu : x*u∈levels Q m)
    (hp : ∀ z∈phases f,x*z∈levels Q m) (hi : Infinite u) (hf : 0<f)
    (hP : P≠0) (hz : aeval u P=0)
    (hn : 2≤n) (hM : 1≤M) (hα : 0≤α) (hJ : 1≤J) (hV : V≤J)
    (hW : (↑(B.R*(F.c*M):ℕ):ℝ)≤J)
    (hδ : (n:ℝ)*(size Q (j+1)-size Q j) ≤ α*size Q j)
    (hsize : size Q (j+buffer F B m)≤V*(n:ℝ)^(d+1)) :
    ∃ Y : Finset ℂ,0∈Y ∧ log (↑((levels Q j).card*Y.card*n^2:ℕ):ℝ) ≤
      MixedSharp.envelope d (w*log (Two.M P)*(V/f))
        (G w P.natDegree (α*V*size Q (buffer F B m)) J)
        (L d w P.natDegree (α*V*size Q (buffer F B m))) n ∧
      Inner S Q j (M*n) Y := by
  have hn' : 1≤n := by omega
  have hn₀ : 0<(n:ℝ) := by positivity
  have hn₁ : 1≤(n:ℝ) := by exact_mod_cast hn'
  have hm := Nat.mul_pos hM hn'
  obtain ⟨E,l,Y,he,hl,hs,h₀,hy,hI⟩ := traces F B hx hu hp hi hf j hm
  have hsmall := (size_mono Q (Nat.le_add_right j (buffer F B m))).trans hsize
  have hVJ : V*(n:ℝ)^(d+1)≤J*(n:ℝ)^(d+1) := by gcongr
  have hq : (size Q (j+1)-size Q j) ≤ α*V*(n:ℝ)^d := by
    apply le_of_mul_le_mul_left _ hn₀
    apply (hδ.trans (mul_le_mul_of_nonneg_left hsmall hα)).trans_eq
    rw [pow_succ]
    ring
  have he' := he.trans ((mul_le_mul_of_nonneg_right hq
    (size_pos Q (buffer F B m)).le).trans_eq (mul_right_comm _ _ _))
  have hs' : ∑ y∈E,(l y:ℝ)≤(V/f)*(n:ℝ)^(d+1) := by
    rw [div_mul_eq_mul_div]
    exact hs.trans (div_le_div_of_nonneg_right hsize (by positivity))
  have hlen : ∀ y∈E,1≤l y ∧ (l y:ℝ)≤J*(n:ℝ)^(d+1) := by
    intro y hy
    refine ⟨hl y hy,(single_le_sum (f:=fun t => (l t:ℝ)) (fun _ _ => by positivity) hy).trans ?_⟩
    apply hs.trans
    have h₁ : 1≤(f:ℝ) := by exact_mod_cast hf
    exact (div_le_self (size_pos ..).le h₁).trans (hsize.trans hVJ)
  have hhh : 2≤B.R*(F.c*(M*n)) :=
    B.pos.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos F.pos hm))
  have hw : (↑(B.R*(F.c*(M*n)):ℕ):ℝ)≤J*(n:ℝ)^2 := by
    rw [←Nat.mul_assoc F.c,←Nat.mul_assoc,Nat.cast_mul]
    exact mul_le_mul hW (le_self_pow₀ hn₁ (by decide : 2≠0)) (by positivity) (by linarith)
  have hq₀ := card_pos.mpr (show (levels Q j).Nonempty from ⟨_,Wulff.one Q j⟩)
  exact ⟨Y,h₀,log_total hJ hn₁ hn' le_rfl hq₀ (hsmall.trans hVJ) h₀
    (log_box hP hz hhh hJ hn₁ hlen hw he' hs' hy),hI⟩

end MixedMahler

end ComplexGap

end Directions.Critical
