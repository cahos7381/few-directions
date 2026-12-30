module

public import Addenda.Limits.BandGapPolygonChart

/-!
# Containment and intersection of vertex sets in a common chart
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Turn Turn.Span Phase

variable {P A B S T U : Finset ℂ} {m n h k l d N : ℕ} {x y z : ℂ} {F G : PlaneMap}


theorem root_order_mono (hm : 0 < m) (hn : 0 < n) (hd : m ∣ n) :
    roots m ⊆ roots n := by
  obtain ⟨d,rfl⟩ := hd
  intro x hx
  rw [mem_roots hn,pow_mul,(mem_roots hm).mp hx,one_pow]

theorem root_order_subset (hm : 0 < m) (hn : 0 < n) :
    roots m ⊆ roots n ↔ m ∣ n := by
  refine ⟨fun h => ?_,root_order_mono hm hn⟩
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  exact hζ.dvd_of_pow_eq_one _ ((mem_roots hn).mp (h ((mem_roots hm).mpr hζ.pow_eq_one)))

theorem root_order_meet (hm : 0 < m) (hn : 0 < n) :
    roots m ∩ roots n = roots (m.gcd n) := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  apply Subset.antisymm
  · intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    obtain ⟨k,hk⟩ := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ((mem_roots hm).mp hx))
      (orderOf_dvd_of_pow_eq_one ((mem_roots hn).mp hy))
    rw [mem_roots hg,hk,pow_mul,pow_orderOf_eq_one,one_pow]
  exact subset_inter (root_order_mono hg hm (Nat.gcd_dvd_left ..))
    (root_order_mono hg hn (Nat.gcd_dvd_right ..))

theorem root_order_join (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    roots m ∪ roots n ⊆ roots k ↔ m.lcm n ∣ k := by
  rw [union_subset_iff,root_order_subset hm hk,root_order_subset hn hk,Nat.lcm_dvd_iff]

end BandGap

end Directions
