/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDLabels
public import Profile31.Fibres.FibreMin

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Error intervals for minima at a prescribed size. Both choices of
the optional marked unit segment are included. -/

open IntermediateField Real

variable {d k : ℕ} {q : ℂ} {v : Fin d → ℂ} {f : Finset ℂ → ℕ}
  {e : ℕ} {a b : ℝ}

def prices (f : Finset ℂ → ℕ) (k : ℕ) (mark : Bool) :=
  {n | ∃ A, Fibres.eligible mark k A ∧ f A=n}

def minimum (f : Finset ℂ → ℕ) (k : ℕ) (mark : Bool) :=
  sInf (prices f k mark)

def estimate (d k e : ℕ) (a b : ℝ) :=
  main d (log (log k))-a*d/log (log k) ≤ (e:ℝ)*log k/k ∧
    (e:ℝ)*log k/k ≤ main d (log (log k))+b*d/log (log k)

theorem estimate_of_bounds (hk : 2≤k) (mark : Bool)
    (hl : ∀ A : Finset ℂ, A.card=k →
      (k:ℝ)*(main d (log (log k))-a*d/log (log k)) ≤ (f A:ℝ)*log k)
    (hu : ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      (f A:ℝ)*log k≤(k:ℝ)*(main d (log (log k))+b*d/log (log k))) :
    estimate d k (minimum f k mark) a b := by
  obtain ⟨A,h₀,h₁,ha,h⟩ := hu
  have hm : f A∈prices f k mark := ⟨A,⟨ha,fun _ => ⟨h₀,h₁⟩⟩,rfl⟩
  have hn : minimum f k mark∈prices f k mark := Nat.sInf_mem ⟨_,hm⟩
  obtain ⟨B,hB,he⟩ := hn
  have hp : 0<(k:ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ hp,mul_comm,←he]
    exact hl B hB.1
  rw [div_le_iff₀ hp,mul_comm _ (k:ℝ)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le hm))
    (log_natCast_nonneg k)).trans h

theorem escape_estimate (hd : 1≤d) (hk : 2≤k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (hs : Transcendental ℚ q)
    (hv : LinearIndependent ℚ⟮q⟯ v) (mark : Bool) :
    estimate d k (minimum (fun A => (missed A q v).card) k mark) 16 18 := by
  refine estimate_of_bounds hk mark ?_ ?_
  · rintro A rfl
    exact simplex_lower_uniform hd hk hl ha hs hv
  have hw : ({0,1}:Finset ℂ).card=2 := by simp
  obtain ⟨A,hA,hc,he⟩ := simplex_upper_uniform hd hk (hw.le.trans hk) (by linarith) ha
    hs.ne_zero (infinite hs) v
  rw [hw] at he
  norm_num at he
  exact ⟨A,hA (by simp),hA (by simp),hc,he⟩

theorem joint_estimate (hd : 1≤d) (hk : 2≤k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (hs : Transcendental ℚ q)
    (hv : LinearIndependent ℚ⟮q⟯ v) (mark : Bool) :
    estimate d k (minimum (fun A => joint A q v) k mark) 16 28 := by
  refine estimate_of_bounds hk mark ?_ ?_
  · rintro A rfl
    exact joint_lower hd hk hl ha hs hv
  obtain ⟨A,hA,hc,he⟩ := joint_marked hd hk (W:={0,1}) (by simp) hl ha hs.ne_zero
    (infinite hs) v
  exact ⟨A,hA (by simp),hA (by simp),hc,(mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_right _ (d+1))) (log_natCast_nonneg k)).trans he⟩

theorem direction_estimate (hd : 1≤d) (hk : 2≤k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (hs : Transcendental ℚ q)
    (hv : LinearIndependent ℚ⟮q⟯ v) (mark : Bool) :
    estimate d k (Fibres.leastExcess (template q v) k mark) 16 28 := by
  have hi := infinite hs
  apply estimate_of_bounds (f:=fun A => excess A (template q v)) hk mark
  · rintro A rfl
    exact (joint_lower hd hk hl ha hs hv).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (price_bounds hk hs.ne_zero hi.ne_one v).1) (log_natCast_nonneg _))
  obtain ⟨A,hA,hc,he⟩ := joint_marked hd hk (W:={0,1}) (by simp) hl ha hs.ne_zero hi v
  exact ⟨A,hA (by simp),hA (by simp),hc,(mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (price_bounds (by rwa [hc] : 2≤A.card) hs.ne_zero hi.ne_one v).2)
    (log_natCast_nonneg k)).trans he⟩

theorem unmarked_escape (hd : 1≤d) (hk : 2≤k) (hl : 64≤log (log k))
    (ha : (d:ℝ)^2≤log k) (hs : Transcendental ℚ q)
    (hv : LinearIndependent ℚ⟮q⟯ v) :
    |(minimum (fun A => (missed A q v).card) k false:ℝ)*log k/k -
      main d (log (log k))| ≤ 16*d/log (log k) := by
  have ht := (escape_estimate hd hk hl ha hs hv false).1
  obtain ⟨A,_,hc,he⟩ := simplex_upper_uniform hd hk (W:=∅) (by simp) (by linarith) ha
    hs.ne_zero (infinite hs) v
  simp only [card_empty,Nat.cast_zero,zero_add] at he
  have hm : (missed A q v).card∈prices (fun B => (missed B q v).card) k false :=
    ⟨A,⟨hc,by simp⟩,rfl⟩
  rw [abs_le]
  refine ⟨by linarith only [ht],?_⟩
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_comm,mul_comm _ (k:ℝ)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le hm))
    (log_natCast_nonneg k)).trans he

end Directions.Critical.ComplexGap.SharpD
