/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotPole

/-!
# Counting unordered rational pairs by endpoint multiplicities
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

variable {c : ℝ} {A : Finset (ℚ × ℚ)}

/-- Rational representatives in the interval (0,1) are ordered within each pair.
The denominator conditions refer to reduced fractions. -/
theorem endpoint_count (hc : c≠0) (hh : 0<h) (hA : (A:Set _) ⊆ solutions c)
    (hd : ∀ q∈A, q.1.den ∣ h ∧ q.2.den ∣ h) :
    2*A.card+2 ≤ weight (pole c) (ends h (pole c)) := by
  let L (q : ℚ × ℚ) := point q.1
  let R (q : ℚ × ℚ) := point q.2
  let T := ends h (pole c)
  let E := T.filter (fun x => partner (pole c) x = x)
  have ho := outside hc
  have h1 := one_mem_roots hh
  have ht := (tangent c).partner_eq norm_one ho
  have h1T : 1∈T := mem_filter.mpr ⟨h1,by rw [ht];exact h1⟩
  have h1E : 1∈E := mem_filter.mpr ⟨h1T,ht⟩
  have data (q) (hq : q∈A) :
      L q∈T.erase 1 ∧ R q∈T.erase 1 ∧ partner (pole c) (L q) = R q ∧
      partner (pole c) (R q) = L q := by
    obtain ⟨hr,hl,hs,he⟩ := hA hq
    have hc' := (chord_iff hc hr (hl.trans_lt hs) (hr.trans_le hl) hs).mpr he
    have hl' := point_root hh (hd q hq).1
    have hr' := point_root hh (hd q hq).2
    have hp₁ := hc'.partner_eq (roots_unit hh hl') ho
    have hp₂ := hc'.swap.partner_eq (roots_unit hh hr') ho
    exact ⟨mem_erase.mpr ⟨point_ne_one hr (hl.trans_lt hs),
      mem_filter.mpr ⟨hl',by rw [hp₁];exact hr'⟩⟩,mem_erase.mpr
      ⟨point_ne_one (hr.trans_le hl) hs,mem_filter.mpr ⟨hr',by rw [hp₂];exact hl'⟩⟩,
      hp₁,hp₂⟩
  have coinc {q r} (hq : q∈A) (hr : r∈A) (hl : L q = L r) (hh' : R q = R r) : q=r := by
    obtain ⟨ha,hb,hc,_⟩ := hA hq
    obtain ⟨hu,hv,hw,_⟩ := hA hr
    exact Prod.ext (point_injective ha.le (hb.trans_lt hc) hu.le (hv.trans_lt hw) hl)
      (point_injective (ha.trans_le hb).le hc (hu.trans_le hv).le hw hh')
  have injL : Set.InjOn L A := by
    intro q hq r hr he
    exact coinc hq hr he (by rw [←(data q hq).2.2.1,←(data r hr).2.2.1,he])
  have injR : Set.InjOn R A := by
    intro q hq r hr he
    exact coinc hq hr (by rw [←(data q hq).2.2.2,←(data r hr).2.2.2,he]) he
  have hu : A.image L ∪ A.image R ⊆ T.erase 1 := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact (data q hq).1
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact (data q hq).2.1
  have hi : A.image L ∩ A.image R ⊆ E.erase 1 := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_inter.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
    obtain ⟨r,hr,he⟩ := mem_image.mp hr
    have he' : L r=R q := by rw [←(data r hr).2.2.2,he,(data q hq).2.2.1]
    obtain ⟨ha,hb,hc,_⟩ := hA hq
    obtain ⟨hu,hv,hw,_⟩ := hA hr
    have eq₁ := point_injective (hu.trans_le hv).le hw ha.le (hb.trans_lt hc) he
    have eq₂ := point_injective hu.le (hv.trans_lt hw) (ha.trans_le hb).le hc he'
    have eq : q.1=q.2 := hb.antisymm (by rw [←eq₁,←eq₂];exact hv)
    obtain ⟨hn,hT⟩ := mem_erase.mp (data q hq).1
    exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hT,by rw [(data q hq).2.2.1];simp [R,L,eq]⟩⟩
  have hU := card_le_card hu
  have hI := card_le_card hi
  have hsum := card_union_add_card_inter (A.image L) (A.image R)
  rw [card_image_of_injOn injL,card_image_of_injOn injR] at hsum
  have ht' := card_erase_add_one h1T
  have he' := card_erase_add_one h1E
  change 2*A.card+2 ≤ T.card + E.card
  omega

theorem bounded_order (hc : c≠0) (hh : 0<h) (hA : (A:Set _) ⊆ solutions c)
    (hd : ∀ q∈A, q.1.den ∣ h ∧ q.2.den ∣ h) :
    A.card ≤ 4 ∧ (4 ≤ A.card → (c=2 ∨ c= -2) ∧ 24∣h) := by
  have ht := (tangent c).partner_eq norm_one (outside hc)
  have h1 := one_mem_roots hh
  have h1T : 1∈ends h (pole c) := mem_filter.mpr ⟨h1,by rw [ht];exact h1⟩
  have hw := tangent_total hh (nonzero c) (outside hc) h1T ht
  have hcount := endpoint_count hc hh hA hd
  refine ⟨by omega,fun h => ?_⟩
  obtain ⟨hr,hd'⟩ := Tangent.normalized hh (nonzero c) (outside hc) (tangent c) (by omega)
  exact ⟨quarter hc hr,hd'⟩

end Cotangent
