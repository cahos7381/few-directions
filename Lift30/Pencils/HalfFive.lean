/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfCollision

/-!
# A strictly expanding graph on torsion points has at most five rows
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
  {F : Form} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {h m : ℕ}

theorem Expands.five (e : Expands v T X Y) (hh : 0<h) (a : Sample T X Y h F) :
    T.card≤5 := by
  rcases lt_or_ge (v 2) 1 with hv|hv
  · exact (e.dyadic_four hv hh a.hx a.hy a.hi a.hj).trans (by decide)
  have hv' : v 2=1 := le_antisymm
    (by rw [show (2:ℂ)=1+1 by norm_num];exact v.map_add_le (map_one v).le (map_one v).le) hv
  by_contra! hc
  induction h using Nat.strong_induction_on generalizing F X Y with
  | ind h ih =>
    rcases Nat.even_or_odd h with h'|h'
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp h'
      have hm : 0<m := by omega
      have hk := cut hm a.hy
      obtain ⟨t,ht,hl⟩ : ∃ t : ℂ, Sign t ∧ 2<(halfClass T Y m t).card := by
        by_cases h : 2<(halfClass T Y m 1).card
        · exact ⟨1,Or.inl rfl,h⟩
        exact ⟨-1,Or.inr rfl,by omega⟩
      let S := halfClass T Y m t
      have hs : S⊆T := filter_subset ..
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by unfold S;omega)
      have hr := hs hi
      let s := X i^m
      have hu : Sign s := Polar.half_sign hm (a.hx _ hr)
      have hx (j) (hj : j∈T) : X j^m=s := e.sign hv' hm a hr hj
      rcases Nat.even_or_odd m with he|he
      · have hcop : (m+1).Coprime (2*m) := by
          apply Nat.Coprime.mul_right
          · rw [Nat.coprime_two_right,Nat.odd_iff]
            rw [Nat.even_iff] at he
            omega
          rw [Nat.coprime_self_add_left];exact Nat.coprime_one_left _
        obtain ⟨G,hg,hg'⟩ := Form.moved hh hcop a.proper.top
        have hG (j) (hj : j∈T) : G.Holds (s*X j) (Y j^m*Y j) := by
          rw [←hx _ hj,←pow_succ,←pow_succ]
          exact hg' _ (a.hx _ hj) _ (a.hy _ hj) (a.holds _ hj)
        have hG' := power_proper a hh hcop (by omega) hg (fun j hj => by
          rw [pow_succ,pow_succ,hx j hj];exact hG j hj)
        have cmp := Form.compare (F:=G.scale s t) (a.hi.mono (coe_subset.mpr hs)) (a.hj.mono (coe_subset.mpr hs))
          a.proper.top (show 2<S.card by unfold S;omega)
          (fun j hj => by
            rw [Form.scale_iff,←(mem_filter.mp hj).2];exact hG j (hs hj)) (fun j hj => a.holds j (hs hj))
        have hy (j) (hj : j∈T) : Y j^m=t := by
          have h := Form.scale_iff.mp (cmp _ _ (a.holds j hj))
          exact mul_right_cancel₀ (unit_ne (roots_unit hh (a.hy j hj)))
            (hG'.unique (hG j hj) h)
        have hc' : Scaled T X Y m (X i)⁻¹ (Y i)⁻¹ := by
          intro j hj
          rw [mem_roots hm,mem_roots hm,mul_pow,mul_pow,inv_pow,inv_pow,hx _ hr,hx j hj,
            hy _ hr,hy j hj,inv_mul_cancel₀ hu.ne,inv_mul_cancel₀ ht.ne]
          exact ⟨rfl,rfl⟩
        exact ih m (by omega) (e.turn (by rw [map_inv₀,valroot v hh (a.hx _ hr),inv_one])
          (by rw [map_inv₀,valroot v hh (a.hy _ hr),inv_one])) hm
          (rescale a (inv_ne_zero (unit_ne (roots_unit hh (a.hx i hr))))
            (inv_ne_zero (unit_ne (roots_unit hh (a.hy i hr)))) hc')
      exact hc.not_ge (e.twice_five hv' he a)
    have := a.odd h'
    omega

end Residue
end HalfFan

end Directions.BandGap.Lift

