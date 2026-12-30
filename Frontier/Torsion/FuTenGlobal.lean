/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenAxis

/-!
# Order-independent descent and the ten-pair bound
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six
namespace Ten

variable {F G : Form} {m h k : ℕ} {x y : ℂ}

theorem power_lift (hd : h∣k) (hx : x^h=1) : x^k=1 := by
  obtain ⟨j,rfl⟩ := hd
  rw [pow_mul,hx,one_pow]

theorem domain_lift (F : Form) (hh : 0<h) (hk : 0<k) (hd : h∣k) :
    dom F h ⊆ dom F k := by
  intro x hx
  obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_roots hk).mpr (power_lift hd ((mem_roots hh).mp hx)),y,
    (mem_roots hk).mpr (power_lift hd ((mem_roots hh).mp hy)),he⟩

theorem realized_at (hf : F.Proper) (hg : F.Mixed) (hh : 0<h) :
    ∃ k : ℕ, 0<k ∧ torsion F=(dom F (h*k) : Set ℂ) := by
  obtain ⟨k,hk,he⟩ := realized hf hg
  refine ⟨k,hk,Set.Subset.antisymm ?_ (dom_subset F (mul_pos hh hk))⟩
  rw [he]
  exact coe_subset.mpr (domain_lift F hk (mul_pos hh hk) (dvd_mul_left k h))

theorem AxisFree.transport (ha : AxisFree F) (r : Relation h F G) (hh : 0<h) :
    AxisFree G := by
  intro k hk x y hx hy he hn
  have hp := mul_pos hh hk
  have hd : k∣h*k := dvd_mul_left k h
  have hu := (r.lift (dvd_mul_right h k)).symm hp
  exact hu.alone hp (ha _ hp) _ _ (power_lift hd hx) (power_lift hd hy) he hn

theorem AxisFree.opposite (ha : AxisFree F) : AxisFree (swap F) := by
  intro h hh x y hx hy he hn
  exact ha h hh y x hy hx (swap_iff.mp he) (swap_iff.mp hn)

theorem AxisFree.local_bound (ha : AxisFree F) (hf : F.Proper) (hg : F.Mixed)
    (hh : 0<h) : (dom F h).card≤10 := by
  by_contra! hl
  have hc := unpaired hf hg hh hl ((alone_iff hf hh).mp (ha h hh))
  have hp : 0<2*h := by omega
  have hu := unpaired_count hf hg hp (by omega) ((alone_iff hf hp).mp (ha _ hp))
  omega

theorem AxisFree.bound (ha : AxisFree F) (hf : F.Proper) (hg : F.Mixed) :
    (torsion F).ncard≤10 := by
  obtain ⟨h,hh,he⟩ := realized hf hg
  rw [he,Set.ncard_coe_finset]
  exact ha.local_bound hf hg hh

theorem global_congr (r : Relation h F G) (hh : 0<h)
    (hf : F.Proper) (hg : F.Mixed) (hf' : G.Proper) (hg' : G.Mixed) :
    (torsion F).ncard=(torsion G).ncard := by
  obtain ⟨a,ha,he⟩ := realized_at hf hg hh
  obtain ⟨b,hb,hu⟩ := realized_at hf' hg' hh
  have hp := mul_pos (mul_pos hh ha) hb
  have hv : torsion F=(dom F (h*a*b) : Set ℂ) :=
    Set.Subset.antisymm (by
      rw [he]
      exact coe_subset.mpr (domain_lift F (mul_pos hh ha) hp (dvd_mul_right _ _))) (dom_subset F hp)
  have hw : torsion G=(dom G (h*a*b) : Set ℂ) :=
    Set.Subset.antisymm (by
      rw [hu]
      exact coe_subset.mpr (domain_lift G (mul_pos hh hb) hp (by rw [mul_right_comm];exact dvd_mul_right _ _)))
      (dom_subset G hp)
  rw [hv,hw,Set.ncard_coe_finset,Set.ncard_coe_finset]
  exact (r.lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).card hp

theorem AxisFree.shrink (ha : AxisFree F) (hf : F.Proper) (hg : F.Mixed)
    (hm : 0<m) (he : Even m) (hx : x^m=1) (hy : y^m=1) (h : F.Holds x y)
    (hc : 8<(dom F (2*m)).card) : dom F (2*m) ⊆ dom F m := by
  have hh : 0<2*m := by omega
  have d := graph_sample (h:=2*m) hf hg
  obtain ⟨u,v,_,_,hr⟩ := descend d hm he (d.free hh ((alone_iff hf hh).mp (ha _ hh))) hc
  have hi : x∈dom F (2*m) := mem_filter.mpr ⟨(mem_roots hh).mpr (doubled_root hx),
    y,(mem_roots hh).mpr (doubled_root hy),h⟩
  have hx' := hr x hi
  rw [mem_roots hm,mem_roots hm,id_eq,value_eq hf h,mul_pow,mul_pow,hx,hy,mul_one,mul_one] at hx'
  intro i hi
  have hu := hr i hi
  rw [mem_roots hm,mem_roots hm,id_eq,mul_pow,mul_pow,hx'.1,hx'.2,one_mul,one_mul] at hu
  exact mem_filter.mpr ⟨(mem_roots hm).mpr hu.1,_,(mem_roots hm).mpr hu.2,d.holds i hi⟩

theorem AxisFree.odd_order (ha : AxisFree F) (hf : F.Proper) (hg : F.Mixed)
    (hm : Odd m) (hx : x^m=1) (hy : y^m=1) (h : F.Holds x y)
    (hc : 8<(torsion F).ncard) :
    ∃ k : ℕ, Odd k ∧ torsion F=(dom F (2*(m*k)) : Set ℂ) := by
  have hp := positive hm
  obtain ⟨k,hk,he⟩ := realized_at hf hg (Nat.mul_pos (by decide : 0<2) hp)
  rw [mul_assoc] at he
  suffices ∀ j : ℕ,0<j → torsion F=(dom F (2*(m*j)) : Set ℂ) →
      ∃ r : ℕ,Odd r ∧ torsion F=(dom F (2*(m*r)) : Set ℂ) from this k hk he
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hj'
    rcases Nat.even_or_odd j with hj₀|hj₀
    · obtain ⟨d,rfl⟩ := even_iff_two_dvd.mp hj₀
      rw [show m*(2*d)=2*(m*d) by ring] at hj'
      have hu : 0<2*(m*d) := by have := mul_pos hp (show 0<d by omega);omega
      have hd : m∣2*(m*d) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have hv := ha.shrink hf hg hu (even_two_mul _) (power_lift hd hx) (power_lift hd hy) h
        (by rw [hj',Set.ncard_coe_finset] at hc;exact hc)
      apply ih d (by omega) (by omega)
      apply Set.Subset.antisymm _ (dom_subset F hu)
      rw [hj']
      exact coe_subset.mpr hv
    exact ⟨j,hj₀,hj'⟩

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
