/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoebaPath

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Phases on a positive real ray and persistence under independent phase changes. -/

namespace ComplexGap

namespace Amoeba

open scoped Topology

open Complex MvPolynomial Metric

variable {d : ℕ} {q : Fin d → ℂ} {u : ℂ} {P : Form d} {L : Leaf q u P}

structure Slice {d : ℕ} (P : Form d) where
  a : Coord d ℤ
  η : ℂ
  ω : Fin d → ℂ
  l : ℝ
  pos : 0<l
  nz : a none ≠ 0
  one : ‖η‖=1
  unit : ∀ i, ‖ω i‖=1
  inj : Set.InjOn (weight (fun i => (a i:ℂ))) ↑P.support
  root : path P a η ω (l:ℂ)=0

theorem slice (h : ¬L.Rigid) (hq : ∀ i,q i≠0) (hu : u≠0) : Nonempty (Slice P) := by
  let c : Coord d ℝ := fun i => Real.log ‖pt q u i‖
  obtain ⟨l,a,x,hl,ha,hx,he,hi⟩ := Leaf.ray h c
  let y := twist (pt q u) (pt x (L.g x))
  have hy : aeval y P=0 := L.eqn x hx
  let e : Coord d ℂ := fun i => (a i:ℂ)*(l:ℂ)
  let θ : Coord d ℂ := fun i => y i/exp (e i)
  have hn (i) : ‖θ i‖=1 := by
    have he' : (e i).re = c i+(pt x (L.g x) i).re := by simp [e,he i]
    have hp : 0<‖pt q u i‖ := norm_pos_iff.mpr (pt_ne hq hu i)
    unfold θ y twist
    rw [norm_div,norm_mul,norm_exp,norm_exp,he',Real.exp_add,Real.exp_log hp]
    exact div_self (mul_pos hp (Real.exp_pos _)).ne'
  refine ⟨⟨a,θ none,fun i => θ (some i),l,hl,ha,hn none,fun i => hn (some i),hi,?_⟩⟩
  have hθ : pt (fun i => θ (some i)) (θ none)=θ := by funext i;cases i <;> rfl
  have ht : twist θ e=y := by
    funext i
    exact div_mul_cancel₀ _ (exp_ne_zero _)
  unfold path
  rw [hθ]
  change aeval (twist θ e) P=0
  rw [ht,hy]

theorem Slice.branch (S : Slice P) (h : Principal q u P) :
    PowerBranch q u (S.a none) (fun i => S.a (some i)) S.η := by
  have hn := path_nonzero h S.inj
    (norm_pos_iff.mp (show 0<‖S.η‖ from S.one ▸ zero_lt_one))
    (fun i => norm_pos_iff.mp (show 0<‖S.ω i‖ from S.unit i ▸ zero_lt_one)) (S.l:ℂ)
  have hp := half_pos S.pos
  have hr := root_stable (path_cont ..) (path_diff P S.a S.η) S.root hn hp
  obtain ⟨ρ,hρ,hb⟩ := Metric.eventually_nhds_iff_ball.mp hr
  let δ := min (ρ/2) (Real.exp (S.l/2)-1)
  have hd : 0<δ := lt_min (half_pos hρ) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hp))
  refine ⟨S.ω,S.unit,δ,hd,?_⟩
  intro w _ hw
  have hw' : w ∈ ball S.ω ρ := by
    rw [mem_ball,dist_eq_norm]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hd.le).mpr (fun i => (hw i).le))
      ((min_le_left ..).trans_lt (half_lt_self hρ))
  obtain ⟨t,ht,hz⟩ := hb w hw'
  have ht' := (abs_lt.mp ((abs_re_le_norm (t-(S.l:ℂ))).trans_lt ht)).1
  rw [sub_re,ofReal_re] at ht'
  refine ⟨exp t,?_,path_specializes h hz⟩
  rw [norm_exp]
  have hs : S.l/2 ≤ t.re := by linarith
  exact le_trans (by dsimp [δ];linarith [min_le_right (ρ/2) (Real.exp (S.l/2)-1)])
    (Real.exp_le_exp.mpr hs)

end Amoeba

end ComplexGap

end Directions.Critical
