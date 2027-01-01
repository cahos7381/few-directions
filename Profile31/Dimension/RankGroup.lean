/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.RankInverse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

/-- Products of height ratios. Ratios from reversed pairs supply inverse factors. -/
def heightGroup (T : Finset Point) : Submonoid ℂ :=
  Submonoid.closure {u : ℂ | ∃ p ∈ T, ∃ z ∈ T, p.2/z.2 = u}

theorem ratio_mem_heightGroup (hp : p ∈ T) {z : Point} (hz : z ∈ T) :
    p.2/z.2 ∈ heightGroup T := Submonoid.subset_closure ⟨p,hp,z,hz,rfl⟩

theorem heightGroup_inv {u : ℂ} (hu : u ∈ heightGroup T) : u⁻¹ ∈ heightGroup T := by
  induction hu using Submonoid.closure_induction with
  | mem v hv =>
    obtain ⟨p,hp,z,hz,rfl⟩ := hv
    rw [inv_div]
    exact ratio_mem_heightGroup hz hp
  | one => rw [inv_one]; exact (heightGroup T).one_mem
  | mul x y _ _ hx hy => rw [mul_inv]; exact (heightGroup T).mul_mem hx hy

namespace MixedRank
open Fibres Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

theorem nonzero (he : ∀ z ∈ T, z.2 ≠ 0) (hu : u ∈ heightGroup T) : u ≠ 0 := by
  induction hu using Submonoid.closure_induction with
  | mem v hv =>
    obtain ⟨p,hp,z,hz,rfl⟩ := hv
    exact div_ne_zero (he _ hp) (he _ hz)
  | one => exact one_ne_zero
  | mul _ _ _ _ hx hy => exact mul_ne_zero hx hy

theorem action (he : ∀ z ∈ T, z.2 ≠ 0) (hu : u ∈ heightGroup T) :
    ∃ M : ℕ, ∀ A : Finset ℂ, 2 ≤ A.card → Action A (M*excess A T) u := by
  induction hu using Submonoid.closure_induction with
  | mem v hv =>
    obtain ⟨p,hp,z,hz,rfl⟩ := hv
    refine ⟨1, fun A ha => ?_⟩
    rw [one_mul]
    exact ⟨(chart p z).2, div_ne_zero (he _ hp) (he _ hz), transversal_near ha he hp hz⟩
  | one =>
    refine ⟨0, fun A _ => ?_⟩
    rw [zero_mul]
    exact ⟨0, one_ne_zero, by simpa [Function.id_def] using Near.refl A⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n+m, fun A ha => ?_⟩
    obtain ⟨b,bx,hf⟩ := hn A ha
    obtain ⟨c,cy,hg⟩ := hm A ha
    refine ⟨x*c+b, mul_ne_zero bx cy, ?_⟩
    rw [add_mul]
    simpa only [Function.comp_def, mul_add, mul_assoc, add_assoc] using hf.comp hg

private theorem enlarge (h : Action A (n*e) u) (hn : n ≤ m) : Action A (m*e) u := by
  obtain ⟨b,hu,hb⟩ := h
  exact ⟨b,hu,hb.mono (Nat.mul_le_mul_right _ hn)⟩

theorem uniform (he : ∀ z ∈ T, z.2 ≠ 0) (h : ∀ i, q i ∈ heightGroup T)
    (hu : u ∈ heightGroup T) :
    ∃ M : ℕ, 0 < M ∧ ∀ A : Finset ℂ, 2 ≤ A.card →
      (∀ i, Action A (M*excess A T) (q i)) ∧ Action A (M*excess A T) u := by
  choose m hm using fun i => action he (h i)
  obtain ⟨n,hn⟩ := action he hu
  let j := ∑ i, m i
  refine ⟨j+n+1, by omega, fun A ha => ⟨?_,enlarge (hn A ha) (by omega)⟩⟩
  intro i
  have hi : m i ≤ j := single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact enlarge (hm i A ha) (by omega)

end MixedRank

end ComplexGap


end Directions.Critical
