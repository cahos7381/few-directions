module

public import Directions.Margin.Mantle27TorusSquare

/-!
# Scaling and power transport of the three coefficient polynomials
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Probe

variable {G : Probe} {k r h e : ℕ} {x y u v : ℂ} {f : ℂ →+ ℂ}

def scale (G : Probe) (r : ℕ) (u v : ℂ) : Probe where
  U := C (u^r*v^2)*G.U.comp (C u*X)
  V := C v*G.V.comp (C u*X)
  W := C (u^r)*G.W.comp (C u*X)

theorem scale_iff :
    (G.scale r u v).Holds r x y ↔ G.Holds r (u*x) (v*y) := by
  simp only [Holds,scale,eval_mul,eval_C,eval_comp,eval_X]
  ring_nf

theorem scaled_zero :
    (G.scale r u v).U.eval 0 = u^r*v^2*G.U.eval 0 := by
  simp [scale]

theorem valid_of_nonzero (h : G.U.eval 0 ≠ 0) (du : G.U.natDegree ≤ k)
    (dv : G.V.natDegree ≤ 2) (dw : G.W.natDegree ≤ k) : G.Valid k :=
  ⟨fun he => h (by rw [he,eval_zero]),du,dv,dw⟩

theorem scale_valid (r : ℕ) (hg : G.Valid k) (h₀ : G.U.eval 0 ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) : (G.scale r u v).Valid k := by
  have hd (P : ℂ[X]) (c : ℂ) : (C c*P.comp (C u*X)).natDegree ≤ P.natDegree := by
    apply (natDegree_C_mul_le ..).trans
    rw [natDegree_comp,natDegree_C_mul hu,natDegree_X,mul_one]
  apply valid_of_nonzero
  · rw [scaled_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)) h₀
  · exact (hd _ _).trans hg.du
  · exact (hd _ _).trans hg.dv
  exact (hd _ _).trans hg.dw

def moved (f : ℂ →+ ℂ) (P : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (P.natDegree+1), C (f (P.coeff i))*X^i

theorem moved_degree (f : ℂ →+ ℂ) (P : ℂ[X]) : (moved f P).natDegree ≤ P.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le ..).trans
    ((natDegree_X_pow i).le.trans (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem moved_zero (f : ℂ →+ ℂ) (P : ℂ[X]) : (moved f P).eval 0 = f (P.eval 0) := by
  rw [moved,eval_finsetSum,Finset.sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [coeff_zero_eq_eval_zero]
  intro i _ hi
  simp [zero_pow hi]

theorem root_power (hh : 0 < h) (hx : x ∈ Directions.roots h) (i : ℕ) :
    x^i ∈ Directions.roots h := by
  rw [Directions.mem_roots hh,← pow_mul,mul_comm,pow_mul,(Directions.mem_roots hh).mp hx,one_pow]

theorem move_eval (hh : 0 < h) (hx : x ∈ Directions.roots h)
    (ht : ∀ x ∈ Directions.roots h, ∀ c : ℂ, f (x*c) = x^e * f c) (P : ℂ[X]) :
    (moved f P).eval (x^e) = f (P.eval x) := by
  rw [moved,eval_finsetSum,eval_eq_sum_range,map_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm (P.coeff i),ht _ (root_power hh hx i),
    ← pow_mul,← pow_mul,mul_comm i,mul_comm]

def move (G : Probe) (f : ℂ →+ ℂ) : Probe := ⟨moved f G.U,moved f G.V,moved f G.W⟩

theorem move_holds (hh : 0 < h) (hx : x ∈ Directions.roots h) (hy : y ∈ Directions.roots h)
    (ht : ∀ x ∈ Directions.roots h, ∀ c : ℂ, f (x*c) = x^e * f c)
    (he : G.Holds r x y) : (G.move f).Holds r (x^e) (y^e) := by
  unfold Holds at he ⊢
  have hl := congrArg f he
  rw [map_add,ht _ (root_power hh hx r),map_add,mul_comm (G.U.eval _),
    ht _ (root_power hh hy 2),mul_comm (G.V.eval _),ht _ hy,map_zero] at hl
  simp only [move,move_eval hh hx ht]
  convert hl using 1
  ring

theorem move_valid (hg : G.Valid k) (hz : f (G.U.eval 0) ≠ 0) : (G.move f).Valid k := by
  apply valid_of_nonzero
  · simpa only [move,moved_zero] using hz
  · exact (moved_degree f G.U).trans hg.du
  · exact (moved_degree f G.V).trans hg.dv
  exact (moved_degree f G.W).trans hg.dw

end Probe

namespace Frame

variable {A : Frame} {S : Finset (ℂ × ℂ)} {x y : ℂ}

def base (A : Frame) : Probe := ⟨C A.F.d*A.R,-A.F.J,C A.F.f*A.R⟩

theorem base_iff : A.base.Holds A.r x y ↔ A.F.Holds x y := by
  simp only [base,Probe.Holds,Fibre.Holds,eval_mul,eval_C,eval_neg,valP]
  ring_nf

theorem base_zero (h : A.R.eval 0 ≠ 0) : A.base.U.eval 0 ≠ 0 := by
  simp [base,A.F.hd,h]

theorem base_valid (h : A.R.eval 0 ≠ 0) : A.base.Valid A.R.natDegree := by
  apply Probe.valid_of_nonzero (base_zero h)
  · exact natDegree_C_mul_le ..
  · simpa only [base,natDegree_neg] using A.F.dj
  exact natDegree_C_mul_le ..

theorem moves (h₀ : A.R.eval 0 ≠ 0) (hn : ¬ A.F.Splits)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hs : Free S Prod.fst Prod.snd A.F.Holds) :
    Moves S Prod.fst Prod.snd A.F.Holds (2*A.price) := by
  intro h e u v hh hc hu hv sc
  let B := A.base.scale A.r u⁻¹ v⁻¹
  have hb : B.U.eval 0 ≠ 0 := by
    unfold B
    rw [Probe.scaled_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu))
      (pow_ne_zero _ (inv_ne_zero hv))) (base_zero h₀)
  have hvb : B.Valid A.R.natDegree := Probe.scale_valid _ (base_valid h₀) (base_zero h₀)
    (inv_ne_zero hu) (inv_ne_zero hv)
  obtain ⟨f,hf,ht⟩ := transport hh hc hb
  let G := B.move f
  have hg : G.U.eval 0 ≠ 0 := by
    simp only [G,Probe.move,Probe.moved_zero,hf,ne_eq,one_ne_zero,not_false_eq_true]
  have hvg : G.Valid A.R.natDegree := Probe.move_valid hvb (hf.trans_ne one_ne_zero)
  refine ⟨G.Holds A.r,⟨?_,?_⟩,?_⟩
  · intro a d ha hd T hT hcard hg'
    have vl := Probe.scale_valid A.r hvg hg ha hd
    have hg'' := linear vl hn (fun p hp => he p (hT hp)) (fun p hp => hy p (hT hp))
      (by omega) (fun p hp => Probe.scale_iff.mpr (hg' p hp))
    exact fun _ _ h => hg''.implies (Probe.scale_iff.mpr h)
  · intro a d ha hd T hT hg'
    exact square (Probe.scale_valid A.r hvg hg ha hd) hn (fun p hp => he p (hT hp))
      (fun p hp => hx p (hT hp)) (fun p hp => hy p (hT hp))
      (fun p hp => hs p (hT hp)) (fun p hp => Probe.scale_iff.mpr (hg' p hp))
  intro p hp
  apply Probe.move_holds hh (sc p hp).1 (sc p hp).2 ht
  apply Probe.scale_iff.mpr
  rw [inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hv]
  exact base_iff.mpr (he p hp)

end Frame
end Directions.Biquad
