/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.MarkedFrame
public import Lift30.Flows.CrossRatio
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Convergence of labelled first variations up to a common translation and homothety
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Exact

open Topology
open _root_.Lift30 (MarkedFrame secTime ClockRigidity)
variable {α I J : Type*} {l : Filter α} {f g : α → ℝ}

def Settles (l : Filter α) (f : α → ℝ) : Prop := ∃ a : ℝ, Tendsto f l (𝓝 a)

theorem fixed (l : Filter α) (a : ℝ) : Settles l (fun _ => a) := ⟨a,tendsto_const_nhds⟩

theorem Settles.congr (h : Settles l f) (he : f =ᶠ[l] g) : Settles l g :=
  ⟨_,h.choose_spec.congr' he⟩

theorem Settles.sub (hf : Settles l f) (hg : Settles l g) :
    Settles l (fun n => f n-g n) := ⟨_,hf.choose_spec.sub hg.choose_spec⟩

theorem Settles.add (hf : Settles l f) (hg : Settles l g) :
    Settles l (fun n => f n+g n) := ⟨_,hf.choose_spec.add hg.choose_spec⟩

theorem Settles.mul (hf : Settles l f) (hg : Settles l g) :
    Settles l (fun n => f n*g n) := ⟨_,hf.choose_spec.mul hg.choose_spec⟩

theorem Settles.div {z : ℝ} (hf : Settles l f) (hg : Tendsto g l (𝓝 z)) (hz : z ≠ 0) :
    Settles l (fun n => f n / g n) := ⟨_,hf.choose_spec.div hg hz⟩

theorem two_eqs {a b : ℝ} (hab : a ≠ b)
    (ha : Settles l (fun n => g n-a*f n))
    (hb : Settles l (fun n => g n-b*f n)) : Settles l f ∧ Settles l g := by
  have hf : Settles l f := by
    apply ((hb.sub ha).div tendsto_const_nhds (sub_ne_zero.mpr hab)).congr
    filter_upwards with n
    apply (div_eq_iff (sub_ne_zero.mpr hab)).mpr
    ring
  refine ⟨hf,(ha.add ((fixed _ a).mul hf)).congr ?_⟩
  filter_upwards with n
  exact sub_add_cancel ..

/-- A finite normalized error in the edge identities. Only the coefficient of
the label variation is evaluated at the approximating configuration. -/
structure ErrorSystem (l : Filter α) (v u : I → ℝ) (t : J → ℝ) (E : I → I → J → Prop)
    (V A B : I → α → ℝ) (d : J → α → ℝ) : Prop where
  inj : Function.Injective v
  eq : ∀ i j k, E i j k → u i-u j=t k*(v i-v j)
  tend : ∀ i, Tendsto (V i) l (𝓝 (v i))
  law : ∀ i j k, E i j k → ∀ᶠ n in l,
    B i n-B j n-t k*(A i n-A j n) = (V i n-V j n)*d k n

variable {v u : I → ℝ} {t : J → ℝ} {E : I → I → J → Prop}
  {V A B : I → α → ℝ} {d : J → α → ℝ}

def shift (w : I → ℝ) (F : I → α → ℝ) (p : I) (a : α → ℝ) (i : I) (n : α) : ℝ :=
  F i n - F p n - (w i - w p)*a n

def amount (v : I → ℝ) (A : I → α → ℝ) (p q : I) (n : α) : ℝ :=
  (A q n - A p n)/(v q - v p)

theorem ErrorSystem.shifted (h : ErrorSystem l v u t E V A B d) (p : I) (a : α → ℝ) :
    ErrorSystem l v u t E V (shift v A p a) (shift u B p a) d := by
  refine ⟨h.inj,h.eq,h.tend,?_⟩
  intro i j k he
  filter_upwards [h.law i j k he] with n hn
  unfold shift
  linear_combination hn - a n * h.eq i j k he

theorem shift_base (w : I → ℝ) (F : I → α → ℝ) (p : I) (a : α → ℝ) :
    shift w F p a p = (fun _ => 0) := by ext; simp [shift]

theorem shift_second (hv : Function.Injective v) (A : I → α → ℝ) {p q : I} (hpq : p ≠ q) :
    shift v A p (amount v A p q) q = (fun _ => 0) := by
  ext
  simp only [shift,amount]
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (hv.ne hpq.symm)),sub_self]

end Directions.BandGap.Lift.Exact
