/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapeExponent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The intrinsic torsion order and its phase factor. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open scoped Pointwise

variable {L : Finset ℂ} {x : ℂ}

theorem torsion.ne (hx : torsion x) : x≠0 := by
  obtain ⟨m,hm,he⟩ := hx
  exact phase_ne hm ((phase_iff hm).mpr he)

theorem torsion_exponent (L : Finset ℂ) :
    ∃ n : ℕ, 0<n ∧ ∀ x∈generated L,torsion x → x^n=1 := by
  let S := insert 1 (L ∪ (L.image Inv.inv))
  obtain ⟨d,p,hp⟩ := Khovanskii.listing S (insert_nonempty ..)
  have hs : ∀ x∈generated L,∃ m : ℕ,x∈S^m := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      refine ⟨1,?_⟩
      rw [pow_one]
      apply mem_insert_of_mem
      rcases hx with hx|hx
      · exact mem_union_left _ hx
      exact mem_union_right _ (mem_image.mpr ⟨_,Set.mem_inv.mp hx,inv_inv x⟩)
    | one => exact ⟨0,one_mem_pow (mem_insert_self ..)⟩
    | mul x y _ _ ha hb =>
      obtain ⟨n,ha⟩ := ha
      obtain ⟨m,hb⟩ := hb
      exact ⟨n+m,by rw [pow_add];exact mul_mem_mul ha hb⟩
  obtain ⟨n,hn,he⟩ := mon_exponent p
  refine ⟨n,hn,fun x hx ht => ?_⟩
  obtain ⟨m,hm⟩ := hs x hx
  rw [←hp,Khovanskii.powers] at hm
  obtain ⟨a,_,rfl⟩ := mem_image.mp hm
  exact he a ht

theorem finite_phase_order (E : Finset ℂ) (he : E.Nonempty)
    (hne : ∀ x∈E,x≠0) (hc : ∀ x∈E,∀ y∈E,x*y∈E) :
    E=phases E.card := by
  have hn := card_pos.mpr he
  apply eq_of_subset_of_card_le _ (phase_card hn).le
  intro x hx
  have hi := mul_right_injective₀ (hne x hx)
  have hsub : E.image (x*·) ⊆ E := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact hc x hx z hz
  have hm := eq_of_subset_of_card_le hsub (card_image_of_injective _ hi).ge
  have hp : ∏ z∈E,z ≠ (0:ℂ) := prod_ne_zero_iff.mpr hne
  apply (phase_iff hn).mpr
  apply mul_right_cancel₀ hp
  rw [one_mul]
  have ht := congrArg (fun F : Finset ℂ => ∏ z∈F,z) hm
  change (∏ z∈E.image (x*·),z)=∏ z∈E,z at ht
  rw [prod_image hi.injOn] at ht
  change (∏ z∈E,x*z)=∏ z∈E,z at ht
  rw [prod_mul_distrib,prod_const] at ht
  exact ht

theorem torsion_order (L : Finset ℂ) :
    ∃ f : ℕ,0<f ∧ ∀ x : ℂ,x^f=1 ↔ x∈generated L ∧ torsion x := by
  obtain ⟨n,hn,he⟩ := torsion_exponent L
  let E := (phases n).filter (·∈generated L)
  have hm (x : ℂ) : x∈E ↔ x∈generated L ∧ torsion x := by
    rw [show E=(phases n).filter (·∈generated L) from rfl,mem_filter,phase_iff hn]
    exact ⟨fun h => ⟨h.2,n,hn,h.1⟩,fun h => ⟨he x h.1 h.2,h.1⟩⟩
  have hp : E.Nonempty := ⟨1,(hm 1).mpr ⟨one_mem _,1,one_pos,one_pow _⟩⟩
  have hh : E=phases E.card := by
    apply finite_phase_order E hp (fun x hx => ((hm _).mp hx).2.ne)
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := (hm x).mp hx
    obtain ⟨hy,hy'⟩ := (hm y).mp hy
    exact (hm _).mpr ⟨mul_mem hx hy,hx'.mul hy'⟩
  have hpos := card_pos.mpr hp
  refine ⟨E.card,hpos,fun x => ?_⟩
  rw [←phase_iff hpos,←hh,hm]

end Shape

open scoped Pointwise Topology
open Real

theorem shape_intrinsic {L : Finset ℂ} (hL : ∀ x∈L,x≠0) (hi : ∃ x∈L,Infinite x) :
    ∃ d f : ℕ, ∃ κ : ℝ, 1≤d ∧ 0<f ∧ 0<κ ∧ Shape.Asymptotic L d κ ∧
      (∀ x : ℂ,x^f=1 ↔ x∈Shape.generated L ∧ Shape.torsion x) ∧
      ∀ {r : ℕ} {ε : ℝ} {S : Finset Chart},
      ∀ v : Fin r → ℂ, (∀ g∈S,g.1∈insert 1 L) →
      (∀ g∈S,g.2∈Submodule.span ℤ (Shape.Words L v)) →
      0<ε → ∀ W : Finset ℂ,
      ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
        ((((S.biUnion fun g => A.image (act g)) \ A).card:ℝ)/k)^d*log k/log (log k) ≤
          r*((f.totient:ℝ)/f)*κ*(d:ℝ)^(d-1)+ε := by
  obtain ⟨d,κ,hd,hκ,hg,h⟩ := shape_classified hL hi
  obtain ⟨f,hf,hf'⟩ := Shape.torsion_order L
  exact ⟨d,f,κ,hd,hf,hκ,hg,hf',fun v hs ht he W =>
    h hf (fun z hz => ((hf' z).mp hz).1) v hs ht he W⟩

end ComplexGap

end Directions.Critical
