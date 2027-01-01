/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoebaOpen
public import Profile31.Torus.ExpandRoot

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A one-dimensional exponential restriction with distinct exponents. -/

namespace ComplexGap

namespace Amoeba

open scoped Topology

open Complex MvPolynomial

variable {d : ℕ} {q : Fin d → ℂ} {u : ℂ} {P : Form d}

def path (P : Form d) (a : Coord d ℤ) (η : ℂ) (v : Fin d → ℂ) (s : ℂ) : ℂ :=
  aeval (twist (pt v η) (fun i => (a i:ℂ)*s)) P

theorem path_exp (P : Form d) (a : Coord d ℤ) (η : ℂ) (v : Fin d → ℂ) (s : ℂ) :
    path P a η v s =
      ∑ m∈P.support, term P (pt v η) m * exp (weight (fun i => (a i:ℂ)) m * s) := by
  rw [path,eval_twist]
  simp only [weight,sum_mul,mul_assoc]

theorem path_cont (P : Form d) (a : Coord d ℤ) (η : ℂ) :
    Continuous (Function.uncurry (path P a η)) := by
  change Continuous (fun p : (Fin d → ℂ) × ℂ => path P a η p.1 p.2)
  simp only [path_exp,term,Fintype.prod_option,pt_none,pt_some]
  fun_prop

theorem path_diff (P : Form d) (a : Coord d ℤ) (η : ℂ) (v : Fin d → ℂ) :
    Differentiable ℂ (path P a η v) := by
  rw [funext (path_exp P a η v)]
  fun_prop

theorem path_nonzero (h : Principal q u P) {a : Coord d ℤ} {η : ℂ} {v : Fin d → ℂ}
    (ha : Set.InjOn (weight (fun i => (a i:ℂ))) ↑P.support)
    (hη : η ≠ 0) (hv : ∀ i,v i ≠ 0) (s : ℂ) : ¬∀ᶠ t in 𝓝 s, path P a η v t=0 := by
  rw [funext (path_exp P a η v)]
  exact exp_distinct (support_nonempty h) ha (fun _ hm => term_ne (pt_ne hv hη) hm)

theorem path_specializes (h : Principal q u P) {a : Coord d ℤ} {η s : ℂ}
    {v : Fin d → ℂ} (hz : path P a η v s=0) :
    Specializes q u (fun i => v i*(exp s)^(a (some i))) (η*(exp s)^(a none)) := by
  apply h.specialize
  change aeval (pt _ _) P=0
  rw [path] at hz
  have ht : pt (fun i => v i*(exp s)^(a (some i))) (η*(exp s)^(a none)) =
      twist (pt v η) (fun i => (a i:ℂ)*s) := by
    funext i
    cases i <;> simp [twist,exp_intCast_mul]
  rw [ht]
  exact hz

end Amoeba

end ComplexGap

end Directions.Critical
