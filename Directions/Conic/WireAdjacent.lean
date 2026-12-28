module

public import Directions.Conic.WireParam

/-!
# Adjacent directions yield consecutive vertices on one fixed branch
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

open Sweep Sweep.Equation Pencil
variable {H : Coeff} {Q : ℕ → ℂ} {F : ℕ → ℝ} {b₁ b₂ : Bool} {α β : ℝ} {f : Branch}

def Corridor (H : Coeff) (p : ℂ) (α β : ℝ) :=
  ∀ t∈Set.Icc α β, (den H).eval t≠0 ∧ (tangent H p).eval t≠0 ∧
    (H 2=0 → (Pencil.vertical H p).eval t≠0) ∧
    Same ((Pencil.vertical H p).eval α/(den H).eval α)
      ((Pencil.vertical H p).eval t/(den H).eval t)

theorem Corridor.rail (h : Corridor H p α β) (hp : eval p H=0) :
    ∃ b, ∀ t∈Set.Icc α β, IsHit (Wiring.rail H b) (point H p t) := by
  by_cases hc : H 2=0
  · refine ⟨true,?_⟩
    intro t ht
    obtain ⟨hv,_,hn,_⟩ := h _ ht
    rw [Wiring.rail,ite_eq_left hc,simple hc]
    refine ⟨?_,point_on hp hv⟩
    have hh : dy H (point H p t)≠0 := by rw [point_dy hv];exact div_ne_zero (hn hc) hv
    rwa [dy_eval,hc,mul_zero,zero_mul,zero_add] at hh
  rcases le_or_gt 0 ((Pencil.vertical H p).eval α/(den H).eval α) with hh|hh
  · refine ⟨true,?_⟩
    intro t ht
    obtain ⟨hv,_,_,he⟩ := h _ ht
    rw [Wiring.rail,ite_eq_right hc,ite_eq_left rfl]
    exact (branch_pair hc (point_on hp hv)).1 (by rw [point_dy hv];exact he.nonneg.mp hh)
  refine ⟨false,?_⟩
  intro t ht
  obtain ⟨hv,_,_,he⟩ := h _ ht
  simp only [Wiring.rail,hc,ite_false,Bool.false_eq_true]
  exact (branch_pair hc (point_on hp hv)).2 (by rw [point_dy hv];exact (he.1.mp hh).le)

theorem no_between (hx : Edge P i p x) (hy : Edge P (i+1) p y)
    (hz : z∈P) (hne : p≠z) (hl : slope p x < slope p z) (hu : slope p z < slope p y) :
    False := by
  have h₁ := rank_strict hx.mem hl
  have h₂ := rank_strict (show slope p z∈slopeSet P from
    (Edge.mem (show Edge P (tick P p z) p z from ⟨hx.fst,hz,hne,rfl⟩))) hu
  have a := hx.at_tick
  have b := hy.at_tick
  unfold tick at a b
  omega

theorem adjacent (hP : Regular P) (hp : eval p H=0) (hx' : eval x H=0)
    (hy' : eval y H=0) (hx : Edge P i p x) (hy : Edge P (i+1) p y)
    (hg : Corridor H p (slope p x) (slope p y)) :
    ∃ b, EmptyArc P (rail H b) x y := by
  have hl := (hx.tick_lt hy (by omega)).le
  have hx₀ := Set.left_mem_Icc.mpr hl
  have hy₀ := Set.right_mem_Icc.mpr hl
  have hx₁ := point_at hp hx' (hP.re_ne hx.snd hx.fst hx.ne.symm) (hg _ hx₀).1
  have hy₁ := point_at hp hy' (hP.re_ne hy.snd hx.fst hy.ne.symm) (hg _ hy₀).1
  obtain ⟨b,hb⟩ := hg.rail hp
  refine ⟨b,hx₁ ▸ hb _ hx₀,hy₁ ▸ hb _ hy₀,?_⟩
  intro z hz hh he
  have hv := point_continuous (H:=H) (p:=p) (fun t ht => (hg t ht).1)
  have ht : z.re ∈ (fun t => (point H p t).re) '' Set.Icc (slope p x) (slope p y) := by
    rcases he with h|h
    · apply intermediate_value_Icc hl hv
      simp only [hx₁,hy₁,Set.mem_Icc]
      exact ⟨h.1.le,h.2.le⟩
    apply intermediate_value_Icc' hl hv
    simp only [hx₁,hy₁,Set.mem_Icc]
    exact ⟨h.1.le,h.2.le⟩
  obtain ⟨t,ht,he'⟩ := ht
  have heq := hit_unique (hb _ ht) hh he'
  subst z
  have hn₁ : slope p x≠t := by
    intro h
    rw [←h,hx₁] at he
    exact he.elim (fun h => (lt_irrefl _ h.1)) (fun h => (lt_irrefl _ h.2))
  have hn₂ : t≠slope p y := by
    intro h
    rw [h,hy₁] at he
    exact he.elim (fun h => (lt_irrefl _ h.2)) (fun h => (lt_irrefl _ h.1))
  obtain ⟨hs,he⟩ := point_slope (hg t ht).1 (hg t ht).2.1
  exact no_between hx hy hz (ne_of_apply_ne _ hs.symm)
    (by rw [he];exact lt_of_le_of_ne ht.1 hn₁) (by rw [he];exact lt_of_le_of_ne ht.2 hn₂)

end Wiring

end Directions
