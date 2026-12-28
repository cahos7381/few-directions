module

public import Directions.Margin.Mantle27TorusSplit

/-!
# Two fractional linear branches contain at most 36 torsion points
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Fibre

variable {F : Fibre} {S : Finset (ℂ × ℂ)}
  {x y : ℂ} {N D : ℂ[X]}

variable {h : ℕ}

theorem small_graph (hh : 0 < h) (ha : Arcs S Prod.fst Prod.snd h)
    (hc : IsCoprime N D) (hd : D ≠ 0) (he : F.poly N D = 0)
    (hs : ∀ p ∈ S, D.eval p.1*p.2 = N.eval p.1) :
    S.card ≤ 18 := by
  obtain ⟨hn,h₁,h₂,h₃⟩ := split_degrees hc hd he
  rw [eq_X_add_C_of_natDegree_le_one h₁,eq_X_add_C_of_natDegree_le_one h₂] at he hs hc h₃
  rw [eq_X_add_C_of_natDegree_le_one h₁] at hn
  rw [eq_X_add_C_of_natDegree_le_one h₂] at hd
  let M : Form := ⟨D.coeff 1,D.coeff 0,N.coeff 1,N.coeff 0⟩
  have hf : M.Proper := split_proper hc hn hd h₃
  have hm : M.Mixed := split_mixed hf he
  have hg : ∀ p ∈ S, M.Holds p.1 p.2 := by
    intro p hp
    simpa [M,Form.Holds] using hs p hp
  apply Form.bound hh _ _ ha hf hm hg
  · intro p hp q hq h
    apply Prod.ext h
    have ht := hg p hp
    rw [h] at ht
    exact hf.unique ht (hg q hq)
  intro p hp q hq h
  apply Prod.ext _ h
  have ht := hg p hp
  rw [h] at ht
  exact hf.inject ht (hg q hq)

theorem graph_bound (hh : 0 < h) (ha : Arcs S Prod.fst Prod.snd h)
    (hd : D ≠ 0) (he : F.poly N D = 0)
    (hs : ∀ p ∈ S, D.eval p.1 ≠ 0 ∧ D.eval p.1*p.2 = N.eval p.1) :
    S.card ≤ 18 := by
  obtain ⟨g,n,d,hg,rfl,rfl,hc⟩ := Torsion.reduce (N:=N) hd
  apply small_graph hh ha hc (right_ne_zero_of_mul hd) (cancel_root hg he)
  intro p hp
  obtain ⟨h₁,h₂⟩ := hs p hp
  rw [eval_mul] at h₁
  rw [eval_mul,eval_mul,mul_assoc] at h₂
  exact mul_left_cancel₀ (left_ne_zero_of_mul h₁) h₂

theorem split_bound (hh : 0 < h) (ha : Arcs S Prod.fst Prod.snd h)
    (he : ∀ p ∈ S, F.Holds p.1 p.2) (hs : F.Splits) :
    S.card ≤ 36 := by
  obtain ⟨N,D,hD,hroot⟩ := hs
  obtain ⟨g,n,d,hg,rfl,rfl,hc⟩ := Torsion.reduce (N:=N) hD
  have hd := right_ne_zero_of_mul hD
  have hr := cancel_root hg hroot
  have hn := (split_degrees hc hd hr).1
  let U := S.filter (fun p => d.eval p.1*p.2 = n.eval p.1)
  have hu : U ⊆ S := filter_subset ..
  have h₁ := small_graph hh (ha.sub hu) hc hd hr (fun _ hp => (mem_filter.mp hp).2)
  have hp' : F.poly (C F.f*d) (C F.d*n) = 0 := by
    unfold poly at hr ⊢
    linear_combination C F.d * C F.f * hr
  have h₂ : (S \ U).card ≤ 18 := by
    apply graph_bound hh (ha.sub sdiff_subset) (mul_ne_zero (C_ne_zero.mpr F.hd) hn) hp'
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    have hne : d.eval p.1*p.2 ≠ n.eval p.1 := fun h => hp' (mem_filter.mpr ⟨hp,h⟩)
    have h₃ := congrArg (eval p.1) hr
    have h₄ := he p hp
    have hP := val_ne h₄ (unit_ne (ha.right p hp))
    simp only [poly,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_zero] at h₃
    unfold Holds at h₄
    have hz : F.d*n.eval p.1*p.2 = F.f*d.eval p.1 := by
      apply mul_left_cancel₀ (mul_ne_zero hP (sub_ne_zero.mpr hne))
      linear_combination n.eval p.1*d.eval p.1*h₄ - p.2*h₃
    have hnn : n.eval p.1 ≠ 0 := by
      intro h
      rw [h,mul_zero,zero_mul] at hz
      have hv := (mul_eq_zero.mp hz.symm).resolve_left F.hf
      apply hne
      rw [hv,zero_mul,h]
    simp only [eval_mul,eval_C]
    exact ⟨mul_ne_zero F.hd hnn,hz⟩
  rw [card_sdiff_of_subset hu] at h₂
  omega

end Fibre
end Directions.Biquad
