module

public import Lift30.Background.Orders.TorsionSigns

/-!
# Two independently rotated orbits of all roots of unity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

variable {ι : Type*} {T : Finset ι} {x y : ι → ℂ} {p q u v : ℂ} {h : ℕ}

theorem matching (hh : 0 < h) (arc : Arcs T x y h)
    (hi : Set.InjOn x ↑T) (hj : Set.InjOn y ↑T)
    (hp : p ≠ 0) (hp' : ‖p‖ ≠ 1) (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1)
    (hne : p^2 ≠ q^2) (he : ∀ i ∈ T, fan p (x i) = fan q (y i)) : T.card ≤ 56 :=
  Sample.bound (x := x) (y := y) (p := p) (q := q) (h := h)
    ⟨hh,hi,hj,arc,hp,hp',hq,hq',hne,
      fun i hi => (rel_iff (arc.left i hi) (arc.right i hi) hp' hq').mpr (he i hi)⟩

theorem common_order (hx : ∀ i ∈ T, ∃ m : ℕ, 0 < m ∧ (x i)^m = 1)
    (hy : ∀ i ∈ T, ∃ m : ℕ, 0 < m ∧ (y i)^m = 1) :
    ∃ h : ℕ, 0 < h ∧ ∀ i ∈ T, x i ∈ roots h ∧ y i ∈ roots h := by
  choose! m hm using hx
  choose! n hn using hy
  let h := ∏ i ∈ T, (m i*n i)
  have hh : 0 < h := prod_pos (fun i hi => Nat.mul_pos (hm i hi).1 (hn i hi).1)
  refine ⟨h,hh,?_⟩
  intro i hi
  have hd : m i*n i ∣ h := dvd_prod_of_mem _ hi
  rw [mem_roots hh,mem_roots hh]
  constructor
  · obtain ⟨k,hk⟩ := dvd_trans (dvd_mul_right _ _) hd
    rw [hk,pow_mul,(hm i hi).2,one_pow]
  obtain ⟨k,hk⟩ := dvd_trans (dvd_mul_left _ _) hd
  rw [hk,pow_mul,(hn i hi).2,one_pow]

theorem arcs (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : ∀ i ∈ T, ∃ m : ℕ, 0 < m ∧ (x i)^m = 1)
    (hy : ∀ i ∈ T, ∃ m : ℕ, 0 < m ∧ (y i)^m = 1) :
    ∃ h : ℕ, 0 < h ∧ Arcs T (fun i => u*x i) (fun i => v*y i) h := by
  obtain ⟨h,hh,hr⟩ := common_order hx hy
  refine ⟨h,hh,?_,?_,u⁻¹,v⁻¹,inv_ne_zero (unit_ne hu),inv_ne_zero (unit_ne hv),?_⟩
  · intro i hi
    rw [norm_mul,hu,roots_unit hh (hr i hi).1,one_mul]
  · intro i hi
    rw [norm_mul,hv,roots_unit hh (hr i hi).2,one_mul]
  intro i hi
  rw [inv_mul_cancel_left₀ (unit_ne hu),inv_mul_cancel_left₀ (unit_ne hv)]
  exact hr i hi

def wheel (u p : ℂ) : Set (Submodule ℝ ℂ) :=
  {L | ∃ z : ℂ, (∃ m : ℕ, 0 < m ∧ z^m = 1) ∧ L = ray (u*z-p)}

theorem finite_test {S : Set ι} {b : ℕ} (h : ∀ T : Finset ι, ↑T ⊆ S → T.card ≤ b) :
    S.Finite ∧ S.ncard ≤ b := by
  have hf : S.Finite := by
    by_contra hi
    obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq hi (b+1)
    have := h T hT
    omega
  refine ⟨hf,?_⟩
  have ht := h hf.toFinset (by simp)
  rwa [← Set.ncard_coe_finset,hf.coe_toFinset] at ht

theorem wheels (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hp : p ≠ 0) (hp' : ‖p‖ ≠ 1) (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1)
    (hne : p^2 ≠ q^2) : (wheel u p ∩ wheel v q).Finite ∧
    (wheel u p ∩ wheel v q).ncard ≤ 56 := by
  apply finite_test
  intro T hT
  choose! x hx using fun i (hi : i ∈ T) => (hT hi).1
  choose! y hy using fun i (hi : i ∈ T) => (hT hi).2
  obtain ⟨h,hh,ar⟩ := arcs (T := T) (x := x) (y := y) hu hv
    (fun i hi => (hx i hi).1) (fun i hi => (hy i hi).1)
  refine matching hh ar ?_ ?_ hp hp' hq hq' hne ?_
  · intro i hi j hj e
    exact (hx i hi).2.trans ((congrArg (fun z => ray (z-p)) e).trans (hx j hj).2.symm)
  · intro i hi j hj e
    exact (hy i hi).2.trans ((congrArg (fun z => ray (z-q)) e).trans (hy j hj).2.symm)
  intro i hi
  have h₁ : u*x i ≠ p := fun e => hp' (e ▸ ar.left i hi)
  have h₂ : v*y i ≠ q := fun e => hq' (e ▸ ar.right i hi)
  exact (ray_eq_iff (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)).mp ((hx i hi).2.symm.trans (hy i hi).2)

end Torsion

end Directions
