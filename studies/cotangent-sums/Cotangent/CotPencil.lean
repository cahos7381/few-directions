/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotTheorem

/-!
# Complete equality criterion for five lines through a tangent point
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Tangent

theorem rotate_le (hh : 0<h) (ho : ‖p‖≠1) (hu : u∈Cotangent.roots h) :
    weight p (ends h p) ≤ weight (u*p) (ends h (u*p)) := by
  have hnorm := roots_unit hh hu
  have hq : ‖u*p‖≠1 := by rw [norm_mul,hnorm,one_mul];exact ho
  refine Nat.add_le_add (rotate_ends hh ho hu) (card_le_card_of_injOn (u * ·) ?_
    (mul_right_injective₀ (unit_ne hnorm)).injOn)
  intro x hx
  obtain ⟨hx,hfix⟩ := mem_filter.mp hx
  have hx' := (mem_filter.mp hx).1
  have hr := mul_mem_roots hh hu hx'
  have hf := (Solo.rotate_through hnorm (through_partner (roots_unit hh hx') ho)).partner_eq
    (roots_unit hh hr) hq
  rw [hfix] at hf
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by rw [hf];exact hr⟩,hf⟩

theorem rotate (hh : 0<h) (ho : ‖p‖≠1) (hu : u∈Cotangent.roots h) :
    weight (u*p) (ends h (u*p)) = weight p (ends h p) ∧
    (ends h (u*p)).card = (ends h p).card := by
  have hnorm := roots_unit hh hu
  have hq : ‖u*p‖≠1 := by rw [norm_mul,hnorm,one_mul];exact ho
  have hu' := inv_mem_roots hh hu
  have hw := rotate_le hh hq hu'
  have he := rotate_ends hh hq hu'
  rw [inv_mul_cancel_left₀ (unit_ne hnorm)] at hw he
  exact ⟨hw.antisymm (rotate_le hh ho hu),he.antisymm (rotate_ends hh ho hu)⟩

private theorem pole_weight (hh : 0<h) (hd : 24∣h) {c : ℝ} (hc : c=2 ∨ c= -2) :
    weight (pole c) (ends h (pole c)) = 10 := by
  have hn : c≠0 := by rcases hc with rfl|rfl <;> norm_num
  have ht := (tangent c).partner_eq norm_one (outside hn)
  have h1 : 1∈ends h (pole c) := mem_filter.mpr
    ⟨one_mem_roots hh,by rw [ht];exact one_mem_roots hh⟩
  apply (tangent_total hh (nonzero c) (outside hn) h1 ht).antisymm
  rcases hc with rfl|rfl
  · rw [show 10=2*positive.card+2 by rw [card_positive]]
    apply endpoint_count hn hh positive_subset
    intro q hq
    simp only [positive,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;>
      exact ⟨dvd_trans (by norm_num) hd,dvd_trans (by norm_num) hd⟩
  rw [show 10=2*negative.card+2 by rw [card_negative]]
  apply endpoint_count hn hh negative_subset
  intro q hq
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  simp only [positive,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl <;>
    exact ⟨dvd_trans (by norm_num [reflect]) hd,dvd_trans (by norm_num [reflect]) hd⟩

theorem existence (hh : 0<h) (hd : 24 ∣ h) (hu : u^2 = -1) :
    weight (1+u) (ends h (1+u)) = 10 ∧ (ends h (1+u)).card = 8 := by
  have h6 : u^4=1 := by rw [show u^4=(u^2)^2 by ring,hu];norm_num
  have hr : u∈roots h := by
    obtain ⟨m,h₁⟩ := dvd_trans (by decide : 4∣24) hd
    rw [mem_roots hh,h₁,pow_mul,h6,one_pow]
  have hu' : u≠1 := by intro he;rw [he] at hu;norm_num at hu
  obtain ⟨c,hc,he⟩ : ∃ c : ℝ, (c=2 ∨ c= -2) ∧ 1+u=pole c := by
    rcases eq_or_eq_neg_of_sq_eq_sq u Complex.I (hu.trans Complex.I_sq.symm) with hi|hi
    · exact ⟨2,Or.inl rfl,by rw [hi,pole];push_cast;ring⟩
    · exact ⟨-2,Or.inr rfl,by rw [hi,pole];push_cast;ring⟩
  have hn := outside (show c≠0 by rcases hc with rfl|rfl <;> norm_num)
  have hw := pole_weight hh hd hc
  rw [he]
  have h1 := one_mem_roots hh
  have ht := (tangent c).partner_eq norm_one hn
  have htg : Through (pole c) u u := by
    have h := tangent c
    unfold Through at h ⊢
    rw [←he] at h ⊢
    linear_combination u^2*h+(1-u)*hu
  have ht' := htg.partner_eq (roots_unit hh hr) hn
  have ha : {u,(1:ℂ)}⊆(ends h (pole c)).filter fun t => partner (pole c) t=t := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by rw [ht'];exact hr⟩,ht'⟩
    rw [mem_singleton] at hx
    rw [hx]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,by rw [ht];exact h1⟩,ht⟩
  have hb := card_le_card ha
  rw [card_pair hu'] at hb
  have hg := tangent_bound hn (T:=ends h (pole c)) (fun _ h => roots_unit hh (mem_filter.mp h).1)
  refine ⟨hw,?_⟩
  unfold weight at hw
  omega

/-- A contact line (possibly a tangent) contributes two to the weight. -/
theorem five_iff (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hu : t∈Cotangent.roots h) (ht : Through p t t) :
    weight p (ends h p) = 10 ↔
    24 ∣ h ∧ (p = t*(1+Complex.I) ∨ p = t*(1-Complex.I)) := by
  have hnorm := roots_unit hh hu
  have htn := unit_ne hnorm
  have hi := inv_mem_roots hh hu
  have hq : ‖t⁻¹*p‖≠1 := by rw [norm_mul,norm_inv,hnorm,inv_one,one_mul]; exact ho
  have htg := Solo.rotate_through (roots_unit hh hi) ht
  rw [inv_mul_cancel₀ htn] at htg
  rw [←(rotate hh ho hi).1]
  constructor
  · intro hw
    obtain ⟨hr,hd⟩ := normalized hh (mul_ne_zero (inv_ne_zero htn) hp) hq htg
      (by rw [hw];decide)
    have lift (z : ℂ) (he : t⁻¹*p=z) : p=t*z := by rw [←he,mul_inv_cancel_left₀ htn]
    exact ⟨hd,hr.imp (lift _) (lift _)⟩
  · rintro ⟨hd,he|he⟩
    · rw [he,inv_mul_cancel_left₀ htn]
      exact (existence hh hd Complex.I_sq).1
    · rw [he,inv_mul_cancel_left₀ htn,sub_eq_add_neg]
      exact (existence (u := -Complex.I) hh hd (by rw [neg_sq,Complex.I_sq])).1

theorem endpoints (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hu : t∈Cotangent.roots h) (ht : Through p t t)
    (hw : weight p (ends h p) = 10) : (ends h p).card = 8 := by
  have htn := unit_ne (roots_unit hh hu)
  rw [←(rotate hh ho (inv_mem_roots hh hu)).2]
  obtain ⟨hd,he|he⟩ := (five_iff hh hp ho hu ht).mp hw
  · rw [he,inv_mul_cancel_left₀ htn]
    exact (existence hh hd Complex.I_sq).2
  · rw [he,inv_mul_cancel_left₀ htn,sub_eq_add_neg]
    exact (existence (u := -Complex.I) hh hd (by rw [neg_sq,Complex.I_sq])).2

end Tangent

end Cotangent
