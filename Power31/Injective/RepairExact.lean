/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.Repair

/-!
# Exact calibrated slopes in the presence of repaired connections
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Exact

open Topology
open _root_.Lift30 (MarkedFrame secTime ClockRigidity Chart normV normU crossRatio)
variable {α I J : Type*} {l : Filter α}
  {v u : I → ℝ} {t : J → ℝ} {E : I → I → J → Prop}
  {V A B : I → α → ℝ} {d : J → α → ℝ}
  {W : Set J} {P : Set I} {a b i j p q : I} {k m : J}

variable {M : ℝ} {r s z : J} {U : I → α → ℝ} {T : J → α → ℝ}

theorem ErrorSystem.repaired_rigid [l.NeBot] (h : ErrorSystem l v u t E V A B d)
    (hf : Repair v u t E W M) (hd : ∀ k ∈ Seeds t W M, Settles l (d k))
    (hpq : p ≠ q) (hc : ClockRigidity v t E) (ht : Triple t r s z)
    (hr : ∀ᶠ n in l, d r n = 0) (hs : ∀ᶠ n in l, d s n = 0) (hz : ∀ᶠ n in l, d z n = 0) :
    ∀ k, Tendsto (d k) l (𝓝 0) := by
  obtain ⟨X,Y,h',hxy,hd⟩ := h.repaired hf hd hpq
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

theorem Drawing.exact_repaired (h : Drawing l v u t E V U T)
    (hf : Repair v u t E W M) (hpq : p ≠ q) (hc : ClockRigidity v t E)
    (ht : Triple t r s z) (hr : ∀ᶠ n in l, T r n = t r)
    (hs : ∀ᶠ n in l, T s n = t s) (hz : ∀ᶠ n in l, T z n = t z) (j : J) :
    ∀ᶠ n in l, T j n = t j := by
  by_contra! hne
  let f (k : J) (n : α) := T k n - t k
  have hj : ∃ᶠ n in l, f j n ≠ 0 := hne.mono fun _ hn => sub_ne_zero.mpr hn
  obtain ⟨i,F,hF,hi⟩ := dominant _ (hf.finite M) hj
  have hd (k) (hk : k ∈ Seeds t W M) :
      Settles (F : Filter α) (deviation T t (f i) k) := by
    apply bounded_settles
    filter_upwards [hi] with n hn
    change |f k n / f i n| ≤ 1
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hn.1)).mpr (hn.2 _ hk)
  have h0 (k : J) (hk : ∀ᶠ n in l, T k n = t k) :
      ∀ᶠ n in (F : Filter α), deviation T t (f i) k n = 0 := by
    filter_upwards [hk.filter_mono hF] with n hn
    simp [deviation,hn]
  have hlim := (h.errors hF (f i)).repaired_rigid hf hd hpq hc ht (h0 _ hr) (h0 _ hs) (h0 _ hz) i
  have he : ∀ᶠ n in (F : Filter α), deviation T t (f i) i n = 1 :=
    hi.mono fun n hn => div_self hn.1
  exact zero_ne_one (tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds he)

theorem Drawing.repair_labels (h : Drawing l v u t E V U T)
    (hf : Repair v u t E W M) (hpq : p ≠ q) (hc : ClockRigidity v t E)
    (ht : Triple t r s z) :
    ∃ C : Change α, C.Small l ∧ ∀ k, ∀ᶠ n in l, C.slopes T k n = t k := by
  obtain ⟨C,hC,hr,hs,hz⟩ := calibrate h.tendT ht
  exact ⟨C,hC,(hC.drawing h).exact_repaired hf hpq hc ht hr hs hz⟩

end Directions.BandGap.Lift.Exact
