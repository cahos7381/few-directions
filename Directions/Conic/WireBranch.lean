module

public import Directions.Conic.WirePencil

/-!
# A single sweep branch containing a monotone path segment
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {Q : ℕ → ℂ} {H : Coeff} {u₁ v₁ : Quad ℝ} {F : ℕ → ℝ}

open Pencil Sweep.Equation

structure Follows (P X : Finset ℂ) (Q : ℕ → ℂ) (m : ℕ) (f : Branch) : Prop where
  hit : ∀ i≤m, IsHit f (Q i)
  back : ∀ y∈P, IsHit f y → y∈X

theorem dy_eval (H : Coeff) (x : ℂ) :
    dy H x=2*H 2*x.im+(slopeY H).eval x.re := by
  simp only [dy,slopeY,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  ring

theorem branch_pair (hc : H 2 ≠ 0) (hp : eval p H=0) :
    (0≤dy H p → IsHit (up H) p) ∧ (dy H p≤0 → IsHit (down H) p) := by
  have hd := discriminant p H
  rw [hp,mul_zero,sub_zero,←dy_eval] at hd
  have hv : 0 ≤ (discr H).eval p.re := hd.symm ▸ (sq_nonneg _)
  have hx := congrArg Real.sqrt hd
  rw [Real.sqrt_sq_eq_abs] at hx
  simp only [IsHit,Branch.hits,Branch.valid,Branch.value,up,down,Polynomial.eval_C,
    Polynomial.eval_neg]
  constructor
  · intro h
    rw [abs_of_nonneg h,dy_eval] at hx
    exact ⟨⟨hv,by positivity⟩,(div_eq_iff (by positivity)).mpr (by linarith)⟩
  intro h
  rw [abs_of_nonpos h,dy_eval] at hx
  exact ⟨⟨hv,by simp [hc]⟩,(div_eq_iff (by simp [hc])).mpr (by linarith)⟩

theorem one_branch (hh : H≠0) (he : X=locus P H) (hi : Set.InjOn re ↑P)
    (hn : 3≤X.card) (hm : 1≤m) (hq : Distinct X Q m)
    (hd : ∀ i≤m, Same (dy H (Q 0)) (dy H (Q i))) :
    ∃ f : Branch, Follows P X Q m f := by
  have hz (p) (hp : p∈X) : eval p H=0 := (mem_filter.mp (he ▸ hp : p∈locus P H)).2
  have hx : X⊆P := he ▸ locus_subset ..
  have hy (y) (hp : y∈P) (hy : eval y H=0) : y∈X := he ▸ mem_filter.mpr ⟨hp,hy⟩
  by_cases hc : H 2=0
  · have hnz : dy H (Q 0)≠0 := by
      intro h
      have ha (i) (hij : i≤m) : Q i ∈ X.filter (fun p => (slopeY H).eval p.re=0) := by
        have ht : dy H (Q i)=0 := by_contra fun hn => (hd i hij).nz.mpr hn h
        rw [dy_eval,hc,mul_zero,zero_mul,zero_add] at ht
        exact mem_filter.mpr ⟨hq.mem i hij,ht⟩
      have hb := (Equation.vertical hc hh (fun _ hp _ hq' => hi (hx hp) (hx hq')) hz).resolve_right
        (by omega)
      exact (not_lt.mpr hb) (one_lt_card.mpr
        ⟨Q 1,ha 1 hm,Q 0,ha 0 (by omega),hq.ne (by decide) hm⟩)
    refine ⟨straight H,fun i hij => ?_,fun y hp h => hy y hp ((simple hc).mp h).2⟩
    have h := (hd i hij).nz.mp hnz
    rw [dy_eval,hc,mul_zero,zero_mul,zero_add] at h
    exact (simple hc).mpr ⟨h,hz _ (hq.mem i hij)⟩
  rcases le_or_gt 0 (dy H (Q 0)) with ht|ht
  · exact ⟨up H,fun i hij => (branch_pair hc (hz _ (hq.mem _ hij))).1 ((hd _ hij).nonneg.mp ht),
      fun y hp h => hy _ hp (real_hit hc (.inl h))⟩
  exact ⟨down H,fun i hij => (branch_pair hc (hz _ (hq.mem _ hij))).2 ((hd _ hij).1.mp ht).le,
    fun y hp h => hy _ hp (real_hit hc (.inr h))⟩

end Wiring

end Directions
