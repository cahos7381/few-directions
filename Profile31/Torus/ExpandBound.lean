/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandFibre
public import Profile31.Cube.CubeMany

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

private theorem step_power (hu : Action A e u) (hs : Step A r t) (j : ℕ) :
    Step A (r + 2*(j*e)) (u^j*t) := by
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    rw [pow_succ',mul_assoc,Nat.succ_mul j e, mul_add, ←add_assoc]
    exact hu.scale ih

theorem steps (hq : ∀ i, Action A e (q i)) (hu : Action A e u) (hs : Step A (4*e) t)
    (a : Index d n) : Step A ((6+2*d)*n*e) (vector q u a*t) := by
  let b : Fin d → Fin (n+1) := fun i => (a.2 i).castSucc
  have h : Step A (4*e + 2*(d*n*e)) (mon q a.2*t) :=
    (Dimension.word_action hq b).scale hs
  rw [vector,mul_assoc (u ^ (a.1:ℕ))]
  apply (step_power hu h (a.1:ℕ)).mono
  have h₀ : (a.1:ℕ) ≤ n := a.1.isLt.le
  have h₁ : 0 < n := Nat.zero_lt_of_lt a.1.isLt
  have h₂ := Nat.mul_le_mul_right e h₀
  have h₃ : e ≤ n*e := Nat.le_mul_of_pos_left _ h₁
  nlinarith

private theorem divided (h : Expansion q u) (ht : t ≠ 0) (n : ℕ) (x : ℂ) :
    ((univ.filter fun f : Index d n → Bool =>
      (∑ i, if f i then vector q u i*t else 0) = x).card)^2 ≤ 2^Fintype.card (Index d n) := by
  convert fibre h n (x/t) using 3
  ext f
  rw [mem_filter,mem_filter,encode,eq_div_iff ht,sum_mul]
  simp [ite_mul]

private theorem cube_aux {ι : Type} [Fintype ι] [inst : DecidableEq ι]
    (v : ι → ℂ) (ha : 2≤A.card) (hs : ∀ i, Step A e (v i)) (he : 4*e≤A.card)
    (hf : ∀ x : ℂ, ((univ.filter fun ε : ι → Bool =>
      (∑ i, if ε i then v i else 0) = x).card)^2 ≤ 2^Fintype.card ι) :
    2^Fintype.card ι ≤ A.card^4 := by
  have hi : inst = Classical.typeDecidableEq ι := Subsingleton.elim _ _
  subst inst
  exact cube_many v ha hs he hf

theorem finite (he : Expansion q u) (ha : 2 ≤ A.card) (ht : t ≠ 0)
    (hq : ∀ i, Action A e (q i)) (hu : Action A e u) (hs : Step A (4*e) t)
    (hn : 4*(6+2*d)*n*e ≤ A.card) :
    2^(n^(d+1)) ≤ A.card^4 := by
  have hr : 4*((6+2*d)*n*e) ≤ A.card := by
    simpa [Nat.mul_assoc] using hn
  have h := cube_aux (fun i : Index d n => vector q u i*t) ha
    (steps hq hu hs) hr (divided he ht n)
  have hi : Fintype.card (Index d n) = n^(d+1) := by simp [Index,Axis,pow_succ']
  exact (congrArg (fun j : ℕ => 2^j) hi.symm).le.trans h

theorem bound (he : Expansion q u) (ha : 2 ≤ A.card) (ht : t ≠ 0)
    (hq : ∀ i, Action A e (q i)) (hu : Action A e u) (hs : Step A (4*e) t) :
    MixedRank.constant d (4*(6+2*d)) (log 2/2) * (A.card:ℝ)^(d+1) ≤
      (e:ℝ)^(d+1) * (1+log (1+A.card:ℝ)) := by
  have hp := Dimension.step_pos (card_pos.mp (by omega : 0<A.card)) ht hs
  refine MixedRank.inverse d ha (by omega) (by omega)
    (div_pos (log_pos (by norm_num)) (by norm_num)) ?_
  intro n hn
  have h := finite he ha ht hq hu hs hn
  have hl := log_le_log (by positivity) (show (2:ℝ)^(n^(d+1)) ≤ (A.card:ℝ)^4 by exact_mod_cast h)
  rw [log_pow,log_pow] at hl
  push_cast at hl
  linarith

end Expand

/-- A uniform specialization branch forces the additional logarithmic power. -/
theorem expansion_lower (he : ∀ z ∈ T, z.2 ≠ 0)
    (hn : ∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0)
    (q : Fin d → ℂ) {u : ℂ} (hq : ∀ i, q i ∈ heightGroup T)
    (hu : u ∈ heightGroup T) (hb : Expansion q u) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 2 ≤ A.card →
      c * (A.card:ℝ)^(d+1) ≤ (excess A T:ℝ)^(d+1)*(1+Real.log (1+A.card:ℝ)) := by
  obtain ⟨M,hM,hact⟩ := MixedRank.uniform he hq hu
  have hc := MixedRank.constant_pos d (by omega : 0 < 4*(6+2*d))
    (div_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) (by norm_num : (0:ℝ)<2))
  refine ⟨_/(M:ℝ)^(d+1), div_pos hc (by positivity), fun A ha => ?_⟩
  obtain ⟨t,ht,hs⟩ := Dimension.translation ha he hn
  have he' : excess A T ≤ M*excess A T := Nat.le_mul_of_pos_left _ hM
  obtain ⟨h₁,h₂⟩ := hact A ha
  have hh := Expand.bound hb ha ht h₁ h₂ (hs.mono (Nat.mul_le_mul_left 4 he'))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine hh.trans_eq ?_
  rw [Nat.cast_mul, mul_pow]
  ring

end ComplexGap


end Directions.Critical
