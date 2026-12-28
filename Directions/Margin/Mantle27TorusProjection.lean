module

public import Directions.Margin.Mantle27TorusNormalize

/-!
# Many solutions force the phase into the cyclotomic field
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

open IntermediateField

namespace Dyadic

variable {h : ℕ} {u v z : ℂ}

theorem projection (hh : 0 < h) (hz : z ≠ 0) :
    ∃ f : ℂ →+ ℂ, f z = 1 ∧
      (∀ x ∈ Directions.roots h, ∀ c : ℂ, f (x*c) = x^1 * f c) ∧
      ∀ c, f c ∈ ℚ⟮Directions.Apex.edge h⟯ := by
  let : NeZero h := ⟨hh.ne'⟩
  let K := ℚ⟮Directions.Apex.edge h⟯
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one K hz
  let f : ℂ →+ ℂ := (algebraMap K ℂ).toAddMonoidHom.comp π.toAddMonoidHom
  have hf (c : ℂ) : f c = algebraMap K ℂ (π c) := rfl
  refine ⟨f,by rw [hf,hπ,map_one],?_,fun c => (π c).property⟩
  intro x hx c
  obtain ⟨k,_,rfl⟩ := (Directions.Apex.edge_root hh).eq_pow_of_pow_eq_one
    ((Directions.mem_roots hh).mp hx)
  let w : K := AdjoinSimple.gen ℚ (Directions.Apex.edge h)
  rw [hf,hf,pow_one,show Directions.Apex.edge h ^ k * c = w^k • c by
    rw [Algebra.smul_def,map_pow];rfl,map_smul,smul_eq_mul,map_mul,map_pow]
  rfl

theorem projected_eval {f : ℂ →+ ℂ} (hf : ∀ c, f c ∈ ℚ⟮Directions.Apex.edge h⟯)
    (Q : ℂ[X]) {z : ℂ} (hz : z ∈ ℚ⟮Directions.Apex.edge h⟯) :
    (Probe.moved f Q).eval z ∈ ℚ⟮Directions.Apex.edge h⟯ := by
  let K := ℚ⟮Directions.Apex.edge h⟯
  rw [Probe.moved,eval_finsetSum]
  apply K.sum_mem
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X]
  exact K.mul_mem (hf _) (K.pow_mem hz i)

theorem recover_phase {A : Frame} {B : Probe} {f : ℂ →+ ℂ}
    (hr : A.r = 0) (hp : A.R = twin) (hu : u ≠ 0)
    (hf : ∀ c, f c ∈ ℚ⟮Directions.Apex.edge h⟯)
    (ha : A.Agrees ((B.move f).scale A.r u v)) :
    u⁻¹ ∈ ℚ⟮Directions.Apex.edge h⟯ := by
  let K := ℚ⟮Directions.Apex.edge h⟯
  obtain ⟨w,hw,hW,_⟩ := ha
  have ev (x : ℂ) : v^2 * (Probe.moved f B.U).eval (u*x) = w* (-(x-1)^2) := by
    have h := congrArg (eval x) hW
    simpa only [Probe.scale,Probe.move,hr,hp,pow_zero,one_mul,eval_mul,eval_C,eval_comp,
      eval_X,twin_value] using h
  have he (x : ℂ) (hx : x ∈ K) : -(u⁻¹*x-1)^2 ∈ K := by
    have h₀ := ev 0
    have h₁ := ev (u⁻¹*x)
    rw [mul_inv_cancel_left₀ hu] at h₁
    norm_num at h₀
    let U := Probe.moved f B.U
    have hn : U.eval 0 ≠ 0 :=
      right_ne_zero_of_mul (h₀.trans_ne (neg_ne_zero.mpr hw))
    have hh : -(u⁻¹*x-1)^2 = -(U.eval x)/(U.eval 0) := by
      apply (eq_div_iff hn).mpr
      apply mul_left_cancel₀ (show v^2 ≠ 0 from
        left_ne_zero_of_mul (h₀.trans_ne (neg_ne_zero.mpr hw)))
      unfold U
      linear_combination (-(u⁻¹*x-1)^2)*h₀ + h₁
    rw [hh]
    exact K.div_mem (K.neg_mem (projected_eval hf _ hx)) (projected_eval hf _ K.zero_mem)
  have hc := K.sub_mem (he 1 K.one_mem) (he (-1) (K.neg_mem K.one_mem))
  have h₄ : (4:ℂ) ∈ K := by norm_num
  convert K.div_mem hc h₄ using 1
  ring

theorem many_phase {A : Frame} {S : Finset (ℂ × ℂ)}
    (hr : A.r = 0) (hp : A.R = twin) (hh : 0 < h)
    (hu : u ≠ 0) (hv : v ≠ 0) (hs : Scaled S Prod.fst Prod.snd h u v)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hc : 8 < S.card) : u⁻¹ ∈ ℚ⟮Directions.Apex.edge h⟯ := by
  have h₀ : A.R.eval 0 ≠ 0 := by rw [hp];exact twin_zero_ne
  let B := A.base.scale A.r u⁻¹ v⁻¹
  have hb : B.U.eval 0 ≠ 0 := by
    unfold B
    rw [Probe.scaled_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu))
      (pow_ne_zero _ (inv_ne_zero hv))) (Frame.base_zero h₀)
  have hvb : B.Valid A.R.natDegree :=
    Probe.scale_valid _ (Frame.base_valid h₀) (Frame.base_zero h₀) (inv_ne_zero hu) (inv_ne_zero hv)
  obtain ⟨f,hf,ht,hc'⟩ := projection hh hb
  let G := B.move f
  have hg : G.U.eval 0 ≠ 0 := by
    simp only [G,Probe.move,Probe.moved_zero,hf,ne_eq,one_ne_zero,not_false_eq_true]
  have hvg : G.Valid A.R.natDegree := Probe.move_valid hvb (hf.trans_ne one_ne_zero)
  have hvs := Probe.scale_valid A.r hvg hg hu hv
  have he' (p) (h : p ∈ S) : (G.scale A.r u v).Holds A.r p.1 p.2 := by
    apply Probe.scale_iff.mpr
    have h₁ : B.Holds A.r (u*p.1) (v*p.2) := by
      apply Probe.scale_iff.mpr
      rw [inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hv]
      exact Frame.base_iff.mpr (he p h)
    simpa only [pow_one] using Probe.move_holds hh (hs p h).1 (hs p h).2 ht h₁
  have hprice : A.price = 8 := by rw [Frame.price,hp,twin_degree]
  apply recover_phase hr hp hu hc' (B:=B) (v:=v)
  exact Frame.linear hvs (Frame.twin_nonsplit hr hp) he
    (fun p h => right_ne_zero_of_mul (unit_ne (roots_unit hh (hs p h).2))) (by omega) he'

end Dyadic

end Directions.Biquad
