module

public import Directions.Margin.TorsionCompare

/-!
# At most eighteen root pairs on a non-monomial fractional linear graph
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion.Form

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F : Form}

theorem antipodes (hi : Set.InjOn x ↑S) (hf : F.Proper) (hm : F.Mixed)
    (he : ∀ i ∈ S, F.Holds (x i) (y i))
    (hg : ∀ i ∈ S, F.Holds (-x i) (-y i)) : S.card ≤ 2 := by
  by_contra! hc
  have h (i) (h : i ∈ S) : F.a*F.c * x i^2 + 0*x i + -(F.b*F.d) = 0 := by
    have h₁ := he i h
    have h₂ := hg i h
    unfold Holds at h₁ h₂
    linear_combination (F.b-F.a*x i)*h₁/2+(F.b+F.a*x i)*h₂/2
  obtain ⟨i,hi',j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hc
  obtain ⟨h₁,_,h₂⟩ := Grid.quadratic_vanish
    (fun e => hij (hi hi' hj e)) (fun e => hik (hi hi' hk e)) (fun e => hjk (hi hj hk e))
    (h i hi') (h j hj) (h k hk)
  rcases mul_eq_zero.mp h₁ with ha|hc <;> rcases mul_eq_zero.mp (neg_eq_zero.mp h₂) with hb|hd
  · exact hf (by rw [ha,hb,zero_mul,zero_mul])
  · exact (hm.1.resolve_left (not_not.mpr ha)) hd
  · exact (hm.2.resolve_left (not_not.mpr hb)) hc
  · exact hf (by rw [hc,hd,mul_zero,mul_zero])

theorem bound {h : ℕ} (hh : 0 < h) (hi : Set.InjOn x ↑T) (hj : Set.InjOn y ↑T)
    (arc : Arcs T x y h)
    (hf : F.Proper) (hm : F.Mixed) (he : ∀ i ∈ T, F.Holds (x i) (y i)) : T.card ≤ 18 := by
  classical
  let B := T.filter (fun i => F.Holds (-x i) (-y i))
  let U := T \ B
  have hb : B ⊆ T := filter_subset ..
  have hu : U ⊆ T := sdiff_subset
  have h₁ := antipodes (hi.mono (coe_subset.mpr hb)) hf hm
    (fun i h => he i (hb h)) (fun i h => (mem_filter.mp h).2)
  obtain ⟨u,v,huv,hvv,sc⟩ := arc.scales
  have h₂ : U.card ≤ 4*4 := by
    apply Moves.bound (moves (hi.mono (coe_subset.mpr hu)) (hj.mono (coe_subset.mpr hu)) hf hm
      (fun i h => he i (hu h))) _ hh huv hvv (fun i h => sc i (hu h))
    intro i h s t hs ht hg
    have hl := he i (hu h)
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      simp only [one_mul,neg_one_mul] at hg
    · exact ⟨rfl,rfl⟩
    · exact False.elim ((unit_ne (arc.right i (hu h)))
        (by linear_combination -(hf.unique hg hl)/2))
    · exact False.elim ((unit_ne (arc.left i (hu h)))
        (by linear_combination -(hf.inject hg hl)/2))
    exact False.elim ((mem_sdiff.mp h).2 (mem_filter.mpr ⟨hu h,hg⟩))
  unfold U at h₂
  rw [card_sdiff_of_subset hb] at h₂
  omega

end Torsion.Form

end Directions
