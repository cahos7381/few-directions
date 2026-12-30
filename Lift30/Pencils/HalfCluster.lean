/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfSingle
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Torsion graphs with one coordinate contained in a single residue class
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open Fu _root_.Directions.Torsion

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {h m : ℕ} {x y : ℂ}

theorem valroot (v : Valuation ℂ Γ) (hh : 0<h) (hx : x∈roots h) : v x=1 := by
  have h := congrArg v ((mem_roots hh).mp hx)
  rw [map_pow,map_one] at h
  rcases lt_trichotomy (v x) 1 with hl|hl|hl
  · exact ((pow_lt_one₀ zero_le hl hh.ne').ne h).elim
  · exact hl
  exact ((one_lt_pow₀ hl hh.ne').ne h.symm).elim

theorem vpower (hx : v x=1) (h : v (x-1)<1) (n : ℕ) : v (x^n-1)<1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,show x^n*x-1=(x^n-1)*x+(x-1) by ring]
    exact v.map_add_lt (by rwa [map_mul,hx,mul_one]) h

theorem dyadic (ht : v 2<1) (hx : v x=1) (h : v (x-1)<1) (hm : Odd m)
    (he : x^m=1) : x=1 := by
  by_contra hn
  have hp : 0<v (x-1) := (pos_iff_ne_zero.mpr (by simpa using sub_ne_zero.mpr hn))
  have hs : v (x+1)<1 := by
    rw [show x+1=(x-1)+2 by ring];exact v.map_add_lt h ht
  have ha : v (x^2-1) < v (x-1) := by
    rw [show x^2-1=(x-1)*(x+1) by ring,map_mul]
    exact (mul_lt_mul_of_pos_left hs hp).trans_eq (mul_one _)
  obtain ⟨n,rfl⟩ := hm
  have hh (i : ℕ) : v ((x^2)^i-1) < v (x-1) := by
    induction i with
    | zero => simpa using hp
    | succ i ih =>
      rw [pow_succ,show (x^2)^i*x^2-1=((x^2)^i-1)*x^2+(x^2-1) by ring]
      exact v.map_add_lt (by rwa [map_mul,map_pow,hx,one_pow,mul_one]) ha
  have hc : v (((x^2)^n-1)*x) < v (x-1) := by rw [map_mul,hx,mul_one];exact hh n
  rw [sub_mul,←pow_mul,←pow_succ,he,one_mul,v.map_sub_swap] at hc
  exact lt_irrefl _ hc

theorem vratio (hy : v y=1) (h : v (x-y)<1) : v (x/y-1)<1 := by
  have hn : y≠0 := fun h => by rw [h,map_zero] at hy;exact zero_ne_one hy
  rw [div_sub_one hn,map_div₀,hy,div_one]
  exact h

variable {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {F : Form}

/-- A single residue class gives at most seven pairs when the
torsion order is twice an odd integer. -/
theorem twice_cluster (a : Sample T X Y (2*m) F) (hm : Odd m)
    (hc : ∀ i∈T, ∀ j∈T, v (X i-X j)<1) : T.card≤7 := by
  have hh : 0<2*m := by have := hm.pos;omega
  by_contra! h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
  have hn (i) (hi : i∈T) := unit_ne (roots_unit hh (a.hx i hi))
  have hu (i) (hi : i∈T) := valroot v hh (a.hx i hi)
  have hv (j) (hj : j∈T) := vratio (hu i hi) (hc j hj i hi)
  have hw (j) (hj : j∈T) : v (X j/X i)=1 := by rw [map_div₀,hu j hj,hu i hi,div_one]
  by_cases ht : v 2<1
  · have ha : T.image X ⊆ {X i,-X i} := by
      apply image_subset_iff.mpr
      intro j hj
      have hd : ((X j/X i)^2)^m=1 := by
        rw [←pow_mul,div_pow,(mem_roots hh).mp (a.hx j hj),(mem_roots hh).mp (a.hx i hi),div_one]
      have he := dyadic ht (by rw [map_pow,hw j hj,one_pow]) (vpower (hw j hj) (hv j hj) 2) hm hd
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hn i hi))] at he
      rw [mem_insert,mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp he
    have hb := (card_le_card ha).trans card_le_two
    rw [card_image_of_injOn a.hi] at hb
    omega
  obtain ⟨G,g⟩ := a.chart hm (by omega)
  have ha : T⊆halfClass T X m (X i^m) := by
    intro j hj
    apply mem_filter.mpr
    refine ⟨hj,?_⟩
    have he : (X j/X i)^m=1 := by
      have hd : X j/X i∈roots (2*m) := by
        rw [mem_roots hh,div_pow,(mem_roots hh).mp (a.hx j hj),(mem_roots hh).mp (a.hx i hi),div_one]
      apply (Polar.half_sign hm.pos hd).resolve_right
      intro ha
      have hv' := vpower (hw j hj) (hv j hj) m
      rw [ha,show (-1:ℂ)-1= -2 by norm_num,v.map_neg] at hv'
      exact ht hv'
    rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hn i hi))] at he
  exact h.not_ge ((card_le_card ha).trans
    (g.swap_chart.seven (Polar.half_sign hm.pos (a.hx i hi))))

/-- In arbitrary order we descend while the order is divisible by four.
No simultaneous antipodes are available between genuinely different layers. -/
theorem cluster (a : Sample T X Y h F) (hh : 0<h)
    (hf : ∀ i∈T, ¬F.Holds (-X i) (-Y i))
    (hc : ∀ i∈T, ∀ j∈T, v (X i-X j)<1) : T.card≤8 := by
  by_contra! ht
  induction h using Nat.strong_induction_on generalizing X Y F with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · obtain ⟨u,w,hu,hw,hs⟩ := descend a (by omega) he (a.free hh hf) ht
        obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
        have hv := valroot v (show 0<m by omega) (hs i hi).1
        rw [map_mul,valroot v hh (a.hx i hi),mul_one] at hv
        apply ih m (by omega) (rescale a hu hw hs) (by omega)
        · intro i hi he'
          rw [Form.scale_iff,mul_neg,mul_neg,inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hw] at he'
          exact hf i hi he'
        intro i hi j hj
        rw [←mul_sub,map_mul,hv,one_mul]
        exact hc _ hi _ hj
      have := twice_cluster a he hc
      omega
    have := a.odd he
    omega

end Residue
end HalfFan

end Directions.BandGap.Lift

