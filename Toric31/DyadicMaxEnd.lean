/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.DyadicMaxLimit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer.Dyadic

open Levels RealModel
open scoped Topology

variable {d n s k : ℕ} {V : Finset (ℝ × ℝ)}

/-- Every fixed grid template is eventually strictly below the worst price
even when it is marked and the maximization is unmarked. -/
theorem eventually_below (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (h : Grid V) :
    ∀ᶠ k : ℕ in atTop, ∀ a b : Bool, Cartesian.leastExcess V k a < sSup (prices d s k b) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  have hp : (0:ℝ)<↑(s-1:ℕ) := Nat.cast_pos.mpr (by omega)
  have lt := (fixed_real hd h (fun _ => a)).eventually_lt
    (normalized hd hs hh (fun _ => b)) hp
  filter_upwards [lt,Fibres.loglog_top.eventually (eventually_gt_atTop 0)] with k hk hℓ
  exact lt_of_not_ge fun hge => hk.not_ge
    (mul_le_mul_of_nonneg_left (Free.value_mono hℓ hge d) (Cartesian.norm_pos hd).le)

theorem finite_exclusion (hd : 1≤d) (hs : 2≤s) (hh : d≤s)
    {F : Set (Finset (ℝ × ℝ))} (hF : F.Finite) :
    ∀ᶠ k : ℕ in atTop, ∀ V ∈ F, Grid V → ∀ a b : Bool,
      Cartesian.leastExcess V k a < sSup (prices d s k b) := by
  refine hF.eventually_all.mpr fun V _ => ?_
  by_cases h : Grid V
  · exact (eventually_below hd hs hh h).mono fun _ h' _ => h'
  exact Eventually.of_forall fun _ h' => (h h').elim

/-- The coordinates of any maximizing sequence must escape every bounded box.
This remains true for arbitrary variations of both marking flags. -/
theorem escape (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ V, Grid V → ∀ a b : Bool,
      sSup (prices d s k b) ≤ Cartesian.leastExcess V k a →
        ∃ z∈V, R<z.1 ∨ R<z.2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  let S := (range N).image (fun i => (2:ℝ)^i)
  let Z := (insert (0:ℝ) S) ×ˢ S
  have mem {x : ℝ} (hx : ∃ i : ℕ, x=2^i) (hr : x≤R) : x∈S := by
    obtain ⟨i,rfl⟩ := hx
    have hi : (i:ℝ)<2^i := by exact_mod_cast (Nat.lt_two_pow_self (n:=i))
    exact mem_image.mpr ⟨i,mem_range.mpr (by exact_mod_cast hi.trans (hr.trans_lt hN)),rfl⟩
  filter_upwards [finite_exclusion hd hs hh Z.powerset.finite_toSet] with k hk V hv a b he
  by_contra! h
  refine (hk V (mem_powerset.mpr ?_) hv a b).not_ge he
  intro z hz
  obtain ⟨hx,hy⟩ := hv z hz
  exact mem_product.mpr ⟨mem_insert.mpr (hx.imp_right (fun h' => mem h' (h z hz).1)),
    mem hy (h z hz).2⟩

end Directions.Critical.ComplexGap.Transfer.Dyadic
