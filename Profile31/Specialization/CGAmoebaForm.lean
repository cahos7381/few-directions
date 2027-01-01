/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoebaExp

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The principal equation as a finite exponential sum. -/

namespace ComplexGap

namespace Amoeba

open scoped Topology

open MvPolynomial Complex

abbrev Coord (d : ℕ) (K : Type*) := Option (Fin d) → K
abbrev Index (d : ℕ) := Option (Fin d) →₀ ℕ
abbrev Form (d : ℕ) := MvPolynomial (Option (Fin d)) ℚ

variable {d : ℕ} {q : Fin d → ℂ} {u : ℂ} {P : Form d}
  {m : Index d} {x : Coord d ℂ}

def pt {K : Type*} (q : Fin d → K) (u : K) : Coord d K := fun i => i.elim u q

@[simp] theorem pt_none {K : Type*} (q : Fin d → K) (u : K) : pt q u none=u := rfl

@[simp] theorem pt_some {K : Type*} (q : Fin d → K) (u : K) (i : Fin d) :
    pt q u (some i)=q i := rfl

theorem pt_ne (hq : ∀ i,q i≠0) (hu : u≠0) : ∀ i,pt q u i≠0
  | none => hu
  | some i => hq i

def term (P : Form d) (x : Coord d ℂ) (m : Index d) : ℂ :=
  (P.coeff m:ℂ) * ∏ i,x i^(m i)

def weight (y : Coord d ℂ) (m : Index d) : ℂ :=
  ∑ i, (m i:ℂ)*y i

def twist (x y : Coord d ℂ) : Coord d ℂ := fun i => x i * exp (y i)

theorem eval_mon (P : Form d) (x : Coord d ℂ) (m : Index d) :
    aeval x (monomial m (P.coeff m)) = term P x m := by
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp [term]

theorem eval_sum (P : Form d) (x : Coord d ℂ) :
    aeval x P = ∑ m∈P.support, term P x m := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact sum_congr rfl (fun _ _ => eval_mon ..)

theorem eval_twist (P : Form d) (x y : Coord d ℂ) :
    aeval (twist x y) P = ∑ m∈P.support, term P x m * exp (weight y m) := by
  rw [eval_sum]
  apply sum_congr rfl
  intro m _
  simp only [term,twist,weight,mul_pow,prod_mul_distrib,exp_sum,exp_natCast_mul,mul_assoc]

theorem eval_tangent (P : Form d) (x : Coord d ℂ) :
    x none * aeval x (pderiv none P) = ∑ m∈P.support, term P x m * (m none:ℂ) := by
  conv_lhs => rw [←aeval_X x (R:=ℚ) none,←map_mul,P.as_sum,map_sum,mul_sum,map_sum]
  apply sum_congr rfl
  intro m _
  rw [X_mul_pderiv_monomial,map_nsmul,eval_mon,nsmul_eq_mul,mul_comm]

theorem term_ne (hx : ∀ i,x i≠0) (hm : m∈P.support) : term P x m ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (mem_support_iff.mp hm))
    (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i))

theorem support_nonempty (h : Principal q u P) : P.support.Nonempty := by
  by_contra! he
  have hp := support_eq_empty.mp he
  apply h.simple
  simp [hp]

theorem full (h : Principal q u P) {s : Finset (Index d)} (hs : s⊆P.support)
    (hn : s.Nonempty) (hz : ∑ m∈s,term P (pt q u) m=0) : s=P.support := by
  let Q := ∑ m∈s,monomial m (P.coeff m)
  have hs' : Q.support=s := by
    ext m
    rw [mem_support_iff]
    unfold Q
    rw [coeff_sum]
    simp only [coeff_monomial,sum_ite_eq]
    by_cases hm : m∈s
    · simp [hm,mem_support_iff.mp (hs hm)]
    simp [hm]
  have hQ : aeval (pt q u) Q=0 := by
    unfold Q
    rw [map_sum]
    exact (sum_congr rfl (fun _ _ => eval_mon ..)).trans hz
  by_contra he
  have h' := h.minimal Q (by rw [hs'];exact Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩) hQ
  exact hn.ne_empty (hs'.symm.trans (support_eq_empty.mpr h'))

theorem same_exp (h : Principal q u P) {a : Index d → ℂ}
    (he : ∀ᶠ t in 𝓝 (0:ℂ), ∑ m∈P.support,term P (pt q u) m * exp (a m*t)=0)
    {m l : Index d} (hm : m∈P.support) (hl : l∈P.support) : a m=a l := by
  have hz := exp_class he (a l)
  have hs := full h (filter_subset (fun j => a j=a l) _) ⟨l,mem_filter.mpr ⟨hl,rfl⟩⟩ hz
  have hm' : m∈P.support.filter (fun m => a m=a l) := by rw [hs];exact hm
  exact (mem_filter.mp hm').2

end Amoeba

end ComplexGap

end Directions.Critical
