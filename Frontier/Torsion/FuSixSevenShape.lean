/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixSevenData

/-!
# The only possible coefficient pattern at seven
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {n : ℕ} {r U V W : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem three_zero (hn : 0<n) (hu : U∈cyc n) (hv : V∈cyc n) (hw : W∈cyc n)
    (iu : IsIntegral ℤ U) (iv : IsIntegral ℤ V) (iw : IsIntegral ℤ W)
    (he : U*conj U+V*conj V+W*conj W=2) : U=0 ∨ V=0 ∨ W=0 := by
  let f := fun j : ℕ => if j=0 then U else if j=1 then V else W
  have hm (j) (_ : j∈range 3) : f j∈cyc n := by
    unfold f
    split_ifs <;> assumption
  have hi (j) (_ : j∈range 3) : IsIntegral ℤ (f j) := by
    unfold f
    split_ifs <;> assumption
  have ht : ∑ j∈range 3,f j*conj (f j)=2 := by
    simpa [sum_range_succ,f] using he
  have h := two_count hn hm hi ht
  by_contra! hh
  have hh' : ∀ j∈range 3,f j≠0 := by
    intro j _
    unfold f
    split_ifs <;> first | exact hh.1 | exact hh.2.1 | exact hh.2.2
  rw [filter_eq_self.mpr hh',card_range] at h
  omega

theorem Seven.zero (d : Seven U V W) (hn : 0<n) (ho : Odd n)
    (hu : U∈cyc n) (hv : V∈cyc n) (hw : W∈cyc n)
    (iu : IsIntegral ℤ U) (iv : IsIntegral ℤ V) (iw : IsIntegral ℤ W) : V=0 := by
  obtain ⟨h₀,h₁,h₂⟩ := d
  have h := three_zero hn hu hv ((cyc n).sub_mem hv hw) iu iv (iv.sub iw) h₀
  rcases h with h|h|h
  · subst U
    rw [map_zero,map_sub] at h₀
    rw [map_zero] at h₁ h₂
    have he : V*conj V=0 := by linear_combination h₀+2*h₁-h₂
    simpa using he
  · exact h
  have he := sub_eq_zero.mp h
  subst W
  exact (no_two ho hn hu hv iu iv (by simpa using h₀) h₁).elim

theorem Seven.third (d : Seven U 0 W) (hn : 0<n)
    (hu : U∈cyc n) (hw : W∈cyc n) (iu : IsIntegral ℤ U) (iw : IsIntegral ℤ W) :
    W^(2*n)=1 ∧ ∃ ω : ℂ,IsPrimitiveRoot ω 3 ∧ ω^n=1 ∧ U= -ω*W := by
  obtain ⟨h₀,h₁,h₂⟩ := d
  rw [map_zero,map_sub,map_zero] at h₀
  rw [map_zero] at h₁ h₂
  have hw' : W*conj W=1 := by linear_combination -h₁
  have hu' : U*conj U=1 := by linear_combination h₀+h₁
  have hq : U*conj W+W*conj U=1 := by linear_combination h₂-h₁
  have hnw := unit_ne (norm_one_of hw')
  have hpu := unit_order hn hu iu (norm_one_of hu')
  have hpw := unit_order hn hw iw (norm_one_of hw')
  let ω := -U/W
  have he : ω^2+ω+1=0 := by
    unfold ω
    field_simp
    linear_combination U*W*hq - U^2*hw' - W^2*hu'
  have h3 : ω^3=1 := by linear_combination (ω-1)*he
  have hh : IsPrimitiveRoot ω 3 := by
    have hne : ω≠1 := by intro h;rw [h] at he;norm_num at he
    simpa using prime_root (r:=ω) (k:=0) Nat.prime_three (by simpa using h3) (by simpa using hne)
  refine ⟨hpw,ω,hh,?_,?_⟩
  · apply coprime_one (by decide : Nat.Coprime 2 3)
    · rw [←pow_mul,mul_comm n]
      unfold ω
      rw [div_pow,(even_two_mul n).neg_pow,hpu,hpw,div_one]
    rw [←pow_mul,mul_comm n,pow_mul,h3,one_pow]
  unfold ω
  rw [neg_div,neg_neg,div_mul_cancel₀ _ hnw]

theorem Layer.pattern (d : Layer T X 7 n r) :
    ∃ W ω : ℂ, W^(2*n)=1 ∧ IsPrimitiveRoot ω 3 ∧ ω^n=1 ∧
      d.sums 0=d.sums 3-ω*W ∧ d.sums 1=d.sums 3 ∧ d.sums 2=d.sums 3+W := by
  have hm (j) := (cyc n).sub_mem (d.inside d.pos j) (d.inside d.pos 3)
  have hi (j) := (d.integer d.pos j).sub (d.integer d.pos 3)
  have h := d.seven
  have he := h.zero d.pos d.odd_n (hm 0) (hm 1) (hm 2) (hi 0) (hi 1) (hi 2)
  rw [he] at h
  obtain ⟨hw,ω,ho,hu,hq⟩ := h.third d.pos (hm 0) (hm 2) (hi 0) (hi 2)
  exact ⟨_,ω,hw,ho,hu,by linear_combination hq,sub_eq_zero.mp he,by ring⟩

end Six
end Fu

end Directions.BandGap.Lift
