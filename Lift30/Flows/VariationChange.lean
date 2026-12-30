/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.VariationExact

/-!
# Near-identity changes of frame for converging labelled drawings
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Exact

open Topology
open _root_.Lift30 (MarkedFrame secTime ClockRigidity)
variable {α I J : Type*} {l : Filter α}
  {v u : I → ℝ} {t : J → ℝ} {E : I → I → J → Prop}
  {V A B : I → α → ℝ} {d : J → α → ℝ}
  {W : Set J} {P : Set I} {a b i j p q : I} {k m : J}

variable {r s z : J} {U : I → α → ℝ} {T : J → α → ℝ} {M : ℝ}

structure Change (α : Type*) where
  a : α → ℝ
  b : α → ℝ
  c : α → ℝ
  d : α → ℝ

namespace Change
variable {C : Change α}

structure Small (C : Change α) (l : Filter α) : Prop where
  a : Tendsto C.a l (𝓝 1)
  b : Tendsto C.b l (𝓝 0)
  c : Tendsto C.c l (𝓝 0)
  d : Tendsto C.d l (𝓝 1)

def first (C : Change α) (V U : I → α → ℝ) (i : I) (n : α) : ℝ :=
  C.a n*V i n + C.b n*U i n

def second (C : Change α) (V U : I → α → ℝ) (i : I) (n : α) : ℝ :=
  C.c n*V i n + C.d n*U i n

def slopes (C : Change α) (T : J → α → ℝ) (j : J) (n : α) : ℝ :=
  (C.c n + C.d n*T j n)/(C.a n + C.b n*T j n)

theorem Small.nondegenerate (h : C.Small l) :
    ∀ᶠ n in l, C.a n*C.d n-C.b n*C.c n ≠ 0 := by
  exact ((h.a.mul h.d).sub (h.b.mul h.c)).eventually_ne (by norm_num)

theorem Small.base (h : C.Small l) (he : Tendsto (T k) l (𝓝 (t k))) :
    Tendsto (fun n => C.a n + C.b n*T k n) l (𝓝 1) := by
  simpa using h.a.add (h.b.mul he)

theorem Small.separate (h : C.Small l) (ht : ∀ j, Tendsto (T j) l (𝓝 (t j)))
    (he : ∀ᶠ n in l, T k n ≠ T m n) :
    ∀ᶠ n in l, C.slopes T k n ≠ C.slopes T m n := by
  filter_upwards [h.nondegenerate,(h.base (ht k)).eventually_ne one_ne_zero,
    (h.base (ht m)).eventually_ne one_ne_zero,he] with n hn hk hm hne heq
  have hh := (div_eq_div_iff hk hm).mp heq
  exact mul_ne_zero hn (sub_ne_zero.mpr hne) (by linear_combination hh)

theorem Small.drawing (h : C.Small l) (hd : Drawing l v u t E V U T) :
    Drawing l v u t E (C.first V U) (C.second V U) (C.slopes T) := by
  refine ⟨hd.inj,hd.eq,fun i => ?_,fun i => ?_,fun j => ?_,?_⟩
  · unfold first
    simpa only [one_mul,zero_mul,add_zero] using
      (h.a.mul (hd.tendV i)).add (h.b.mul (hd.tendU i))
  · unfold second
    simpa only [zero_mul,one_mul,zero_add] using
      (h.c.mul (hd.tendV i)).add (h.d.mul (hd.tendU i))
  · have hx : Tendsto (fun n => C.c n + C.d n*T j n) l (𝓝 (t j)) := by
      simpa using h.c.add (h.d.mul (hd.tendT j))
    unfold slopes
    simpa only [Pi.div_def,div_one] using hx.div (h.base (hd.tendT j)) one_ne_zero
  intro i j k he
  filter_upwards [hd.realize i j k he,(h.base (hd.tendT k)).eventually_ne one_ne_zero]
    with n hn hne
  unfold first second slopes
  rw [div_mul_eq_mul_div,eq_div_iff hne]
  linear_combination (C.a n*C.d n-C.b n*C.c n)*hn

end Change

end Directions.BandGap.Lift.Exact
