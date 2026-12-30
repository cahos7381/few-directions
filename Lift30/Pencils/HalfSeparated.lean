/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfSpacing

/-!
# Non-dyadic expansion separates the outputs into distinct residue classes
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {h m : ℕ} {x y z w : ℂ} {F : Form} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}

theorem odd_step (hv : v 2=1) (hh : 0<h) (hx : x∈roots h) (hy : y∈roots h)
    (hz : z∈roots h) (hw : w∈roots h) (hl : v (x-y)<v (z-w)) (hu : v (z-w)≤1) :
    v (x-y)<v (z-w)^2 := by
  rcases hu.eq_or_lt with hu|hu
  · rw [hu,one_pow];exact hl.trans_eq hu
  have eq (a) {b} (hb : b∈roots h) : v (a/b-1)=v (a-b) := by
    rw [div_sub_one (unit_ne (roots_unit hh hb)),map_div₀,valroot v hh hb,div_one]
  have r {a b} (ha : a∈roots h) (hb : b∈roots h) : a/b∈roots h := by
    rw [mem_roots hh,div_pow,(mem_roots hh).mp ha,(mem_roots hh).mp hb,div_one]
  rw [←eq x hy,←eq z hw]
  exact ball_step hv hh (r hx hy) (r hz hw) (by rwa [eq _ hy,eq _ hw]) (by rwa [eq _ hw])

theorem Expands.separated (e : Expands v T X Y) (hv : v 2=1) (hm : 0<m)
    (a : Sample T X Y (2*m) F) (alt : ∀ i∈T,∃ k∈T,Y k^m≠Y i^m)
    {i j : ι} (hi : i∈T) (hj : j∈T) (hne : i≠j) : v (Y i-Y j)=1 := by
  have hh : 0<2*m := by omega
  have hy (i) (hi : i∈T) := valroot v hh (a.hy i hi)
  have hu := v.map_sub_le (hy i hi).le (hy j hj).le
  apply hu.eq_or_lt.resolve_right
  intro hl
  obtain ⟨k,hk,hn⟩ := alt i hi
  have hf : v (Y i-Y k)=1 := by
    apply (v.map_sub_le (hy i hi).le (hy k hk).le).eq_or_lt.resolve_right
    intro h
    have ht := vratio (hy k hk) h
    have hg : Y i/Y k∈roots (2*m) := by
      rw [mem_roots hh,div_pow,(mem_roots hh).mp (a.hy i hi),(mem_roots hh).mp (a.hy k hk),div_one]
    have ht' : (Y i/Y k)^m=1 := by
      apply (Polar.half_sign hm hg).resolve_right
      intro he
      have hp := vpower (valroot v hh hg) ht m
      rw [he,show (-1:ℂ)-1= -2 by norm_num,v.map_neg,hv] at hp
      exact lt_irrefl _ hp
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (unit_ne (roots_unit hh (a.hy k hk))))] at ht'
    exact hn ht'.symm
  have hj' : Y i≠Y j := fun h => hne (a.hj hi hj h)
  have h₁ := odd_step hv hh (a.hx _ hi) (a.hx _ hj) (a.hy _ hi) (a.hy _ hj)
    (e.smaller hi hj hj') hu
  obtain ⟨c,hp,hc,he⟩ := e i hi
  have h₂ := odd_step hv hh (a.hx _ hi) (a.hx _ hj) (a.hx _ hi) (a.hx _ hk)
    (by rw [he _ hj,he _ hk,hf];exact mul_lt_mul_of_pos_left hl hp) (e.close hy hi hk).le
  rw [he _ hj,sq] at h₁
  rw [he _ hj,he _ hk,hf,mul_one,sq] at h₂
  have h₃ := lt_of_mul_lt_mul_right h₁ (show 0≤v (Y i-Y j) from zero_le)
  exact h₂.not_ge (mul_le_mul_of_nonneg_left h₃.le zero_le)

end Residue
end HalfFan

end Directions.BandGap.Lift

