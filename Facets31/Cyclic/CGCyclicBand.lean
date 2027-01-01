/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Types.TypeLaurent
public import Profile31.Dimension.RankGroup

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! One common exponent orders all heights and fixes the endpoint ratio. -/

namespace ComplexGap

namespace Cyclic

open scoped Topology

open GrowthTypes

variable {T : Finset Point} {p₀ p z : Point} {x q : ℂ}

/-- All ratios from the lower endpoint have powers in one closed interval of exponents. -/
structure Band (T : Finset Point) (p z : Point) (N : ℕ) : Prop where
  first : p∈T
  last : z∈T
  external : ∀ w∈T,w.2≠0
  pos : 0<N
  infinite : Infinite (p.2/z.2)
  weights : ∀ w∈T,∃ j≤N, (p.2/w.2)^N=(p.2/z.2)^j

theorem weights (hh : ∀ w∈T,Tied (fun _ : Fin 1 => x) (p₀.2/w.2)) :
    ∃ m : ℕ, 0<m ∧ ∃ f : Point → ℤ, ∀ w∈T,(p₀.2/w.2)^m=x^(f w) := by
  let A := T.image fun w => p₀.2/w.2
  have ha : ∀ u∈A,Tied (fun _ : Fin 1 => x) u := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    exact hh _ hw
  obtain ⟨m,hm,h⟩ := common_power ha
  have hw : ∀ w∈T, ∃ i : ℤ,(p₀.2/w.2)^m=x^i := by
    intro w hw
    obtain ⟨b,hb⟩ := h _ (mem_image_of_mem _ hw)
    exact ⟨b 0,hb.trans (Fin.prod_univ_one _)⟩
  choose! f hf using hw
  exact ⟨m,hm,f,hf⟩

theorem no_order (ht : Admissible T) (hp : p∈T) {n : ℕ} (hn : 0<n)
    (he : ∀ w∈T,(p.2/w.2)^n=1) : False := by
  obtain ⟨u,hu,v,hv,h⟩ := ht.ratio
  apply h n hn
  rw [←div_div_div_cancel_left₀ _ _ (ht.external _ hp),div_pow,he v hv,he u hu,div_one]

theorem band (ht : Admissible T) (hp₀ : p₀∈T) (hx : x≠0)
    (hh : ∀ w∈T,Tied (fun _ : Fin 1 => x) (p₀.2/w.2)) :
    ∃ p z N, Band T p z N := by
  obtain ⟨m,hm,f,hf⟩ := weights hh
  obtain ⟨p,hp,hmin⟩ := exists_min_image T f ⟨p₀,hp₀⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image T f ⟨p₀,hp₀⟩
  let a := fun w => (f w-f p).toNat
  have hs : ∀ w∈T,(p.2/w.2)^m=x^(a w) := by
    intro w hw
    rw [←div_div_div_cancel_left₀ _ _ (ht.external _ hp₀),div_pow,hf _ hw,hf _ hp,
      ←zpow_sub₀ hx,←zpow_natCast x (a w),Int.toNat_of_nonneg (sub_nonneg.mpr (hmin w hw))]
  have hle : ∀ w∈T,a w≤a z := fun w hw =>
    Int.toNat_le_toNat (sub_le_sub (hmax w hw) le_rfl)
  have ha : 0<a z := by
    by_contra! h
    apply no_order ht hp hm
    intro w hw
    rw [hs w hw,Nat.eq_zero_of_le_zero ((hle w hw).trans h),pow_zero]
  let N := m*a z
  have hn : 0<N := Nat.mul_pos hm ha
  have hw : ∀ w∈T, ∃ j≤N, (p.2/w.2)^N=(p.2/z.2)^j := by
    intro w hw
    refine ⟨m*a w,Nat.mul_le_mul_left m (hle w hw),?_⟩
    unfold N
    rw [pow_mul,pow_mul,hs _ hw,hs _ hz,←pow_mul,←pow_mul,mul_comm]
  refine ⟨p,z,N,hp,hz,ht.external,hn,?_,hw⟩
  intro k hk he
  apply no_order ht hp (Nat.mul_pos hn hk)
  intro w h
  obtain ⟨j,_,hj⟩ := hw w h
  rw [pow_mul,hj,←pow_mul,mul_comm j,pow_mul,he,one_pow]

end Cyclic

end ComplexGap

end Directions.Critical
