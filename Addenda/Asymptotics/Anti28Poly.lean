module

public import Addenda.Asymptotics.Anti28Curve
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open Polynomial

/-- Univariate polynomial functions of bounded degree. -/
def Poly (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℝ, P.natDegree ≤ r ∧ ∀ t, P.eval t = f t

namespace Poly

variable {r d : ℕ} {f g : ℝ → ℝ} {S : Finset ℝ}

theorem const (r : ℕ) (c : ℝ) : Poly r (fun _ => c) :=
  ⟨C c,by simp,fun t => by simp⟩

theorem id : Poly 1 (fun t => t) := ⟨X,by simp,fun t => by simp⟩

theorem mono (hf : Poly r f) (hr : r ≤ d) : Poly d f := by
  obtain ⟨P,h,u⟩ := hf
  exact ⟨P,h.trans hr,u⟩

theorem add (hf : Poly r f) (hg : Poly r g) : Poly r (fun t => f t + g t) := by
  obtain ⟨P,h,u⟩ := hf
  obtain ⟨Q,k,v⟩ := hg
  exact ⟨P+Q,(natDegree_add_le ..).trans (max_le h k),fun t => by rw [eval_add,u,v]⟩

theorem sub (hf : Poly r f) (hg : Poly r g) : Poly r (fun t => f t - g t) := by
  obtain ⟨P,h,u⟩ := hf
  obtain ⟨Q,k,v⟩ := hg
  exact ⟨P-Q,(natDegree_sub_le ..).trans (max_le h k),fun t => by rw [eval_sub,u,v]⟩

theorem neg (hf : Poly r f) : Poly r (fun t => -f t) := by
  simpa using (const r 0).sub hf

theorem mul (hf : Poly r f) (hg : Poly d g) : Poly (r+d) (fun t => f t * g t) := by
  obtain ⟨P,h,u⟩ := hf
  obtain ⟨Q,k,v⟩ := hg
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add h k),fun t => by rw [eval_mul,u,v]⟩

theorem scale (hf : Poly r f) (c : ℝ) : Poly r (fun t => c * f t) := by
  simpa using (const 0 c).mul hf

theorem mul_const (hf : Poly r f) (c : ℝ) : Poly r (fun t => f t * c) :=
  hf.mul (const 0 c)

theorem sum {ι : Type*} {A : Finset ι} {f : ι → ℝ → ℝ} (h : ∀ i ∈ A, Poly r (f i)) :
    Poly r (fun x => ∑ i ∈ A, f i x) := by
  induction A using Finset.induction_on with
  | empty => simpa using const r 0
  | @insert i A hi ih =>
    have ha := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using (h i (mem_insert_self ..)).add ha

theorem vanish (hf : Poly r f) (hs : r < S.card) (he : ∀ s ∈ S, f s = 0) :
    ∀ t, f t = 0 := by
  obtain ⟨P,h,u⟩ := hf
  have hp : P = 0 := by
    by_contra hn
    have ht : S ⊆ P.roots.toFinset := by
      intro s hS
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn).mpr
      exact (u _).trans (he _ hS)
    exact hs.not_ge ((card_le_card ht).trans
      (P.roots.toFinset_card_le.trans ((card_roots' P).trans h)))
  intro t
  rw [← u,hp,eval_zero]

theorem ext (hf : Poly r f) (hg : Poly r g) (hs : r < S.card)
    (he : ∀ s ∈ S, f s = g s) (t : ℝ) : f t = g t :=
  sub_eq_zero.mp ((hf.sub hg).vanish hs (fun s h => sub_eq_zero.mpr (he s h)) t)

theorem cancel (hf : Poly r f) (hg : Poly d g) (hp : ∃ t, g t ≠ 0)
    (he : ∀ t, f t * g t = 0) (x : ℝ) : f x = 0 := by
  obtain ⟨P,h,u⟩ := hf
  obtain ⟨Q,k,v⟩ := hg
  have ht : P * Q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero,eval_mul,u,v,he]
  have hn : Q ≠ 0 := by
    obtain ⟨t,ht⟩ := hp
    intro hq
    exact ht (by rw [←v,hq,eval_zero])
  rw [←u,(mul_eq_zero.mp ht).resolve_right hn,eval_zero]

def subspace (r : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Poly r f}
  zero_mem' := const r 0
  add_mem' ha hb := add ha hb
  smul_mem' c _ ha := scale ha c

def restrict (S : Finset ℝ) (r : ℕ) : ↥(subspace r) →ₗ[ℝ] (↥S → ℝ) where
  toFun f i := f.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem formula (hs : r < S.card) :
    ∃ L : ↥S → ℝ → ℝ, (∀ i, Poly r (L i)) ∧
      ∀ f, Poly r f → ∀ x, ∑ i : ↥S, f i * L i x = f x := by
  have hin : Function.Injective (restrict S r) := by
    intro f g he
    exact Subtype.ext (funext (ext f.property g.property hs
      (fun t h => congrFun he ⟨t,h⟩)))
  obtain ⟨a,ha⟩ := LinearMap.exists_leftInverse_of_injective (restrict S r)
    (LinearMap.ker_eq_bot.mpr hin)
  refine ⟨fun i => (a (Pi.single i 1)).val,fun i => (a _).property,?_⟩
  intro f hf x
  have hev : restrict S r ⟨f,hf⟩ = ∑ i : ↥S, f i • Pi.single i (1:ℝ) := by
    rw [← univ_sum_single (restrict S r ⟨f,hf⟩)]
    apply sum_congr rfl
    intro i _
    funext j
    simp [Pi.single_apply,restrict]
  have h' := LinearMap.congr_fun ha ⟨f,hf⟩
  change a (restrict S r _) = _ at h'
  rw [hev,map_sum] at h'
  have hx := congrArg (fun g : ↥(subspace r) => g.val x) h'
  simpa only [map_smul,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,LinearMap.id_apply] using hx

theorem linear {y : ℝ → V} (h : ∀ i, Poly d (fun t => y t i)) (L : V →L[ℝ] ℝ) :
    Poly d (fun t => L (y t)) := by
  have he : (fun t => L (y t)) = (fun t => ∑ i, y t i * L (Pi.single i 1)) := by
    funext t
    have hh : y t = ∑ i, y t i • Pi.single i (1:ℝ) := by
      conv_lhs => rw [← univ_sum_single (y t)]
      apply sum_congr rfl
      intro i _
      simpa using (Pi.single_smul' i (y t i) (1:ℝ))
    calc
      _ = L (∑ i, y t i • Pi.single i (1:ℝ)) := congrArg L hh
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
  rw [he]
  exact sum (f:=fun i t => y t i * L (Pi.single i 1)) fun i _ => (h i).mul_const _

end Poly

theorem Form.poly {f : V → ℝ} {y : ℝ → V} {r d : ℕ} (hf : Form r f)
    (h : ∀ i, Poly d (fun t => y t i)) : Poly (r*d) (fun t => f (y t)) := by
  induction hf with
  | zero => exact Poly.const _ _
  | constant => exact Poly.const _ _
  | add ha hb iha ihb => exact iha.add ihb
  | smul c ha ih => exact ih.scale c
  | step ha L ih => simpa only [Nat.succ_mul] using ih.mul (Poly.linear h L)

end Directions.Anti

