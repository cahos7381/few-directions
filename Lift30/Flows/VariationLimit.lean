/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.VariationSeeds

/-!
# Three fixed labels annihilate the limiting clock variation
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

variable {M : ℝ} [l.NeBot] {r s z : J}

structure Triple (t : J → ℝ) (r s z : J) : Prop where
  rs : t r ≠ t s
  rz : t r ≠ t z
  sz : t s ≠ t z

theorem Triple.vanish (h : Triple t r s z) {x y w : ℝ}
    (hr : x+y*t r+w*(t r)^2=0) (hs : x+y*t s+w*(t s)^2=0)
    (hz : x+y*t z+w*(t z)^2=0) (a : ℝ) : x+y*a+w*a^2 = 0 := by
  have hw : w = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.rs)
      (sub_ne_zero.mpr h.rz)) (sub_ne_zero.mpr h.sz))
    linear_combination (t s-t z)*hr - (t r-t z)*hs + (t r-t s)*hz
  have hy : y = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.rs)
    linear_combination hr - hs - ((t r)^2-(t s)^2)*hw
  rw [hw,hy] at hr ⊢
  simpa only [zero_mul] using hr

theorem ErrorSystem.rigid (h : ErrorSystem l v u t E V A B d)
    (hf : FrameSystem v u t E W M) (hd : ∀ k ∈ Seeds t W M, Settles l (d k))
    (hpq : p ≠ q) (hc : ClockRigidity v t E) (ht : Triple t r s z)
    (hr : ∀ᶠ n in l, d r n = 0) (hs : ∀ᶠ n in l, d s n = 0) (hz : ∀ᶠ n in l, d z n = 0) :
    ∀ k, Tendsto (d k) l (𝓝 0) := by
  obtain ⟨X,Y,h',hxy,hd⟩ := h.all hf hd hpq
  choose U hU using fun i => (hxy i).1
  choose Z hZ using fun i => (hxy i).2
  choose F hF using hd
  have he (i j : I) (k : J) (hk : E i j k) :
      Z i-Z j-t k*(U i-U j)=(v i-v j)*F k := by
    have hl := ((hZ i).sub (hZ j)).sub ((tendsto_const_nhds (x:=t k)).mul ((hU i).sub (hU j)))
    have hr' := ((h.tend i).sub (h.tend j)).mul (hF k)
    exact tendsto_nhds_unique_of_eventuallyEq hl hr' (h'.law i j k hk)
  obtain ⟨x,y,w,hw⟩ := hc U Z F he
  have key (j : J) (hj : ∀ᶠ n in l, d j n = 0) : x + y*t j + w*(t j)^2 = 0 :=
    (hw j).symm.trans (tendsto_nhds_unique_of_eventuallyEq (hF j) tendsto_const_nhds hj)
  intro k
  have hzero : F k = 0 := (hw k).trans (ht.vanish (key r hr) (key s hs) (key z hz) _)
  exact hzero ▸ hF k

omit [l.NeBot] in
theorem bounded_settles (l : Ultrafilter α) (f : α → ℝ)
    (h : ∀ᶠ n in (l : Filter α), |f n| ≤ 1) : Settles (l : Filter α) f := by
  have hi : ((l.map f : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-1) 1) := by
    apply le_principal_iff.mpr
    exact h.mono fun n hn => abs_le.mp hn
  obtain ⟨a,_,ha⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (l.map f) hi
  exact ⟨a,ha⟩

end Directions.BandGap.Lift.Exact
