/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallAnchor

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.SmallRate

variable {C : IndexedSpokes} {q : ℝ} (L : C.SmallRate q)
include L

theorem middle_three {i : ℤ} (hm : C.M i = q^2) : C.d i=3 := by
  rw [L.maximum] at hm
  have := (pow_right_strictMono₀ L.grow).injective hm
  omega

theorem gold_high (hs : C.s=3) (he : q^2=q+1) {i : ℤ}
    (hp : L.r (i-1)=1) (hr : L.r i=q) (ht : L.t i=1) :
    C.TripleForm 3 2 q 1 ∨ C.TripleForm 4 2 q 1 := by
  have hq := L.grow
  have h₁ : 1 < L.r i := hr.symm ▸ hq
  have hd₂ : C.d (i+2)=2 := ((L.layer i).skew L.symm h₁).2.2
  have h₂ := L.triple_t hs i
  rw [ht,hr] at h₂
  have hu : L.r (i+1) < 1 := by
    by_contra! h
    linarith [le_mul_of_one_le_right L.pos.le h]
  have hh : 1 < (C.triple L.size (i+1)).rev.r := (one_lt_inv₀ (L.rp _)).mpr hu
  have hd₁ : C.d (i+1)=2 := ((L.layer (i+1)).rev.skew L.symm hh).2.2
  have hi : C.d i ≠ 2 := by
    intro hi
    have h := L.triple_t hs (i-1)
    rw [hp,sub_add_cancel,hr,one_mul,t,sub_add_cancel,L.maximum,hi,
      show (2:ℕ)-1=1 by decide,pow_one] at h
    obtain ⟨j,hj,hj'⟩ := (L.layer (i-1)).equal_param L.symm hp
    change L.a (i-1)*q^j=q-1 at hj'
    interval_cases j
    · rw [pow_zero,mul_one] at hj'
      rw [hj'] at h
      linarith
    rw [pow_one] at hj'
    linarith
  have := L.width i
  have := L.many i
  rcases (show C.d i=3 ∨ C.d i=4 by omega) with h|h
  · exact Or.inl (L.triple_intro hs i h hd₁ hd₂ hr ht)
  exact Or.inr (L.triple_intro hs i h hd₁ hd₂ hr ht)

theorem gold_low (hs : C.s=3) {i : ℤ} (hr : L.r i=q⁻¹)
    (ha : L.a i=q⁻¹*q⁻¹) (hd : C.d i=2) (ht : L.t i=1) :
    C.TripleForm 2 3 q⁻¹ 1 := by
  have hp := L.pos
  have h₁ : C.d (i+1)=3 := by
    apply L.middle_three
    rw [t,ha] at ht
    field_simp at ht
    exact ht
  have h₂ : C.d (i+2)=3 := by
    have h := L.triple_rel hs i
    rw [hr,ht,one_mul] at h
    have hv : L.t (i+1)=q := by
      have hh := h.1
      field_simp at hh
      exact hh
    have hu : 1 < L.r (i+1) := by rw [h.2,hv];exact L.grow
    have hk : L.a (i+1)=q⁻¹ := ((L.layer (i+1)).skew L.symm hu).1
    apply L.middle_three
    rw [t,hk,show i+1+1=i+2 by omega] at hv
    field_simp at hv
    exact hv
  exact L.triple_intro hs i hd h₁ h₂ hr ht

theorem golden_three (hs : C.s=3) (he : q^2=q+1) : C.GoldenTriples q := by
  by_cases hr : ∀ i, L.r i=1
  · exact L.gold_same hs hr
  obtain ⟨i,hp,hi,ht⟩ := L.gold_anchor hs he hr
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  rcases (L.gold_coeff he i).resolve_left hi with ⟨hj,_⟩|⟨hj,ha,hd⟩
  · exact (L.gold_high hs he hp hj ht).imp_right Or.inl
  exact Or.inr (Or.inr (L.gold_low hs hj ha hd ht))

end IndexedSpokes.SmallRate

end Directions.Critical
