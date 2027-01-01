/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Extreme.ExtremeRayCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-- Restrictions on the initial radii from the first two exterior points,
in a basis in which their coordinates are (0,1) and (-r,a). -/
structure InitialRule (A : Finset ℝ) (r a : ℝ) : Prop where
  pr : 0 < r
  pa : 0 < a
  small : ∀ x ∈ A, x < r → (1+a)*x = r
  step : ∀ x ∈ A, r < x → (x-r)/a ∈ A

variable {C : IndexedSpokes} {i j : ℤ} {A : Finset ℝ} {r a : ℝ}

theorem initial_rule (Q : SpokeTriple) (ht : Q.T = 1) (hb : Q.B = {1}) (hf : Q.F = {1}) :
    InitialRule Q.A Q.r Q.a := by
  refine ⟨Q.pr,Q.pa,?_,?_⟩
  · intro x hx hr
    have hs : code (x • Q.x + (1:ℝ) • Q.z) ∈ Q.D := by
      simpa only [ht,one_smul] using (Q.cross _ hx _ Q.right).1
    have hp := zero_lt_one.trans_le (Q.lower x hx)
    obtain ⟨u,hu,v,hv,he⟩ := Q.sum_right hp hs (by rwa [one_mul])
    rw [hf,mem_singleton] at hu
    rw [hb,mem_singleton] at hv
    rw [hu,hv,div_one,one_mul,div_eq_iff Q.pa.ne',one_mul,sub_eq_iff_eq_add,
      div_eq_iff hp.ne'] at he
    rw [he,add_comm 1]
  intro x hx hr
  have hh := Q.mid_left_value hb hx (by rwa [ht,one_mul])
  rwa [ht,one_mul] at hh

theorem first_pair (C : IndexedSpokes) (hs : 3 ≤ C.s) (ht : C.T = 1)
    (hu : C.d (i+1) = 1) (hv : C.d (i+2) = 1) :
    ∃ r a : ℝ, InitialRule (C.A i) r a ∧
      C.p (i+2) = (-r) • C.p i + a • C.p (i+1) := by
  let Q := C.triple hs i
  have he : C.p (i+2) = (-Q.r) • C.p i + Q.a • (C.M (i+1) • C.p (i+1)) := Q.eq
  rw [C.M_of_d_eq_one hu,one_smul] at he
  exact ⟨Q.r,Q.a,initial_rule Q ht (C.B_of_d_eq_one hu) (C.A_of_d_eq_one hv),he⟩

namespace ParallelRow

theorem start (h : C.ParallelRow i) (hs : 3 ≤ C.s) (ht : C.T = 1) :
    ∃ r : ℝ, InitialRule (C.A i) r 1 ∧
      C.p (i+2) = (-r) • C.p i + C.p (i+1) := by
  obtain ⟨r,a,hr,he⟩ := C.first_pair (i:=i) hs ht
    (h.single (by omega) (by omega)) (h.single (by omega) (by omega))
  have hd := h.base (j:=i+2) (by omega) (by omega)
  rw [he,det_add_right,det_smul_right,det_self,mul_zero,zero_add,det_smul_right] at hd
  have ha : a = 1 := mul_right_cancel₀ (C.adj_pos i).ne' (hd.trans (one_mul _).symm)
  subst a
  exact ⟨r,hr,by rwa [one_smul] at he⟩

theorem progression (h : C.ParallelRow i) (hs : 3 ≤ C.s) (ht : C.T = 1)
    (hl : i < j) (hu : j+2 < i+C.s) :
    C.p (j+2) = -C.p j + (2:ℝ) • C.p (j+1) := by
  obtain ⟨r,a,hr,ha,he,hc⟩ := C.triple_symm hs ht j
  rw [C.M_of_d_eq_one (h.single (by omega) (by omega)),one_smul] at he
  have hd := h.base (j:=j+2) (by omega) hu
  rw [he,det_add_right,det_smul_right,det_smul_right,
    h.base hl (by omega),h.base (by omega : i < j+1) (by omega),← add_mul] at hd
  have H : -r+a = 1 := mul_right_cancel₀ (C.adj_pos i).ne' (hd.trans (one_mul _).symm)
  have hr' : r = 1 := hc.resolve_right (fun e => by
    rcases le_total 0 (r-1) with h|h
    · rw [abs_of_nonneg h] at e;linarith
    rw [abs_of_nonpos h] at e
    linarith)
  rw [he,hr',show a = 2 by linarith,neg_smul,one_smul]

theorem all_points (h : C.ParallelRow i) (hs : 3 ≤ C.s) (ht : C.T = 1)
    (he : C.p (i+2) = (-r) • C.p i + C.p (i+1)) (k : ℕ) (hk : k < C.s-1) :
    C.p (i+1+k) = (k:ℝ) • ((-r) • C.p i) + C.p (i+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simpa only [Nat.cast_one,one_smul,show i+1+1=i+2 by omega] using he
    | k+2 =>
      have h₀ := ih k (by omega) (by omega)
      have h₁ := ih (k+1) (by omega) (by omega)
      rw [show i+1+((k+1:ℕ):ℤ) = i+1+k+1 by omega] at h₁
      rw [show i+1+((k+2:ℕ):ℤ) = i+1+k+2 by omega,
        h.progression hs ht (by omega : i < i+1+k) (by omega),h₀,h₁]
      apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] <;> ring

end ParallelRow

end IndexedSpokes

end Directions.Critical
