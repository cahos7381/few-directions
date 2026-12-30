/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.VariationChange

/-!
# Fixing a triple of times and ruling out coalescence of any labels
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

theorem calibrate (h : ∀ k, Tendsto (T k) l (𝓝 (t k))) (ht : Triple t r s z) :
    ∃ C : Change α, C.Small l ∧ (∀ᶠ n in l, C.slopes T r n = t r) ∧
      (∀ᶠ n in l, C.slopes T s n = t s) ∧ (∀ᶠ n in l, C.slopes T z n = t z) := by
  let R (k : J) (n : α) := (t k-t r)/(T k n-T r n)
  let β (n : α) := (R s n-R z n)/(t z-t s)
  let δ (n : α) := R s n+t s*β n
  let C : Change α := ⟨fun n => 1-β n*T r n,β,fun n => t r-δ n*T r n,δ⟩
  have h₀ (k : J) (hk : t r ≠ t k) : Tendsto (R k) l (𝓝 1) := by
    have he := sub_ne_zero.mpr hk.symm
    have hu := (tendsto_const_nhds (x:=t k-t r)).div ((h k).sub (h r)) he
    rw [div_self he] at hu
    exact hu
  have hb : Tendsto β l (𝓝 0) := by
    have hu := ((h₀ s ht.rs).sub (h₀ z ht.rz)).div tendsto_const_nhds
      (sub_ne_zero.mpr ht.sz.symm)
    rw [sub_self,zero_div] at hu
    exact hu
  have hd : Tendsto δ l (𝓝 1) := by
    have hu := (h₀ s ht.rs).add (tendsto_const_nhds (x:=t s) |>.mul hb)
    rw [mul_zero,add_zero] at hu
    exact hu
  have hc : C.Small l := by
    refine ⟨?_,hb,?_,hd⟩
    · have hu := (tendsto_const_nhds (x:=(1:ℝ))).sub (hb.mul (h r))
      rw [zero_mul,sub_zero] at hu
      exact hu
    have hu := (tendsto_const_nhds (x:=t r)).sub (hd.mul (h r))
    rw [one_mul,sub_self] at hu
    exact hu
  have fix (k : J) (hk : t r ≠ t k) (he : ∀ n, δ n = R k n+t k*β n) :
      ∀ᶠ n in l, C.slopes T k n = t k := by
    filter_upwards [(hc.base (h k)).eventually_ne one_ne_zero,
      ((h k).sub (h r)).eventually_ne (sub_ne_zero.mpr hk.symm)] with n hn hne
    apply (div_eq_iff hn).mpr
    simp only [C,he n]
    have hg : R k n * (T k n-T r n) = t k-t r := div_mul_cancel₀ _ hne
    linear_combination hg
  refine ⟨C,hc,?_,fix s ht.rs (fun _ => rfl),fix z ht.rz ?_⟩
  · filter_upwards with n
    simp only [C,Change.slopes,sub_add_cancel,div_one]
  intro n
  have he : β n * (t z-t s) = R s n-R z n := div_mul_cancel₀ _ (sub_ne_zero.mpr ht.sz.symm)
  unfold δ
  linear_combination -he

theorem Drawing.distinct [l.NeBot] (h : Drawing l v u t E V U T)
    (hf : FrameSystem v u t E W M) (hpq : p ≠ q) (hc : ClockRigidity v t E)
    (ht : Triple t r s z) (hs : ∀ᶠ n in l, T k n ≠ T m n) : t k ≠ t m := by
  obtain ⟨C,hC,hr,hs',hz⟩ := calibrate h.tendT ht
  have he := (hC.drawing h).exact_label hf hpq hc ht hr hs' hz
  obtain ⟨n,hn,hk,hm⟩ := ((hC.separate h.tendT hs).and ((he k).and (he m))).exists
  exact (hk ▸ hm ▸ hn)

end Directions.BandGap.Lift.Exact
