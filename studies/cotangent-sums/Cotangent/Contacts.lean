/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.Orthogonal

/-!
# Endpoint multiplicities and the exceptional diameter
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

def ends (h : ℕ) (p : ℂ) := (roots h).filter fun x => partner p x ∈ roots h

theorem swap_hit (hh : 0 < h) (ho : ‖p‖ ≠ 1) (hi : x ∈ hits h p) :
    partner p x ∈ hits h p ∧ partner p (partner p x) = x := by
  obtain ⟨hx,hy,hn⟩ := mem_hits.mp hi
  have ht : Through p (partner p x) x := by
    rw [Through, mul_comm (partner p x) x, add_comm (partner p x)]
    exact through_partner (roots_unit hh hx) ho
  have he := ht.partner_eq (roots_unit hh hy) ho
  refine ⟨mem_hits.mpr ⟨hy,?_,?_⟩,he⟩
  · simpa only [he] using hx
  rw [he]
  exact fun h => hn (by linear_combination h)

theorem swap_ends (hh : 0<h) (ho : ‖p‖≠1) (hx : x∈ends h p) :
    partner p x∈ends h p ∧ partner p (partner p x)=x := by
  obtain ⟨hx',hy⟩ := mem_filter.mp hx
  have he := (through_partner (roots_unit hh hx') ho).swap.partner_eq (roots_unit hh hy) ho
  exact ⟨mem_filter.mpr ⟨hy,by rwa [he]⟩,he⟩

theorem diameter_iff (hx : ‖x‖ = 1) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    partner p x = -x ↔ x^2 = p / conj p := by
  have hn : conj p ≠ 0 := by simpa using hp
  rw [eq_div_iff hn]
  constructor
  · intro h
    have he := through_partner hx ho
    rw [h, Through] at he
    linear_combination -he
  intro he
  apply Through.partner_eq _ hx ho
  unfold Through
  linear_combination -he

theorem reflected (hp : p ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (he : Through p x y) :
    Through p ((p/conj p)/x) ((p/conj p)/y) := by
  have hn : conj p ≠ 0 := by simpa using hp
  let u := p/conj p
  have hu : u * conj p = p := div_mul_cancel₀ _ hn
  change p + (u/x)*(u/y)*conj p = u/x+u/y
  unfold Through at he
  field_simp
  linear_combination u*he + (u - x*y)*hu

theorem ends_gap (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (ends h p).card ≤ (hits h p).card + 2 := by
  let D := (ends h p).filter fun x => partner p x = -x
  have hd : D.card ≤ 2 := by
    have he (x) (hx : x∈D) : (1:ℂ)*x^2+0*x+(-(p/conj p))=0 := by
      obtain ⟨h,hx⟩ := mem_filter.mp hx
      have hr := roots_unit hh (mem_filter.mp h).1
      rw [one_mul,zero_mul,add_zero,(diameter_iff hr hp ho).mp hx,add_neg_cancel]
    by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
    exact one_ne_zero (Grid.quadratic_vanish hxy hxz hyz (he _ hx) (he _ hy) (he _ hz)).1
  have ht : ends h p ⊆ hits h p ∪ D := by
    intro x hx
    by_cases he : partner p x = -x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
    obtain ⟨hr,hy⟩ := mem_filter.mp hx
    exact mem_union_left _ (mem_hits.mpr ⟨hr,hy,he⟩)
  exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add_left hd _))

theorem rotate_ends {u : ℂ} (hh : 0 < h) (ho : ‖p‖ ≠ 1) (hu : u ∈ roots h) :
    (ends h p).card ≤ (ends h (u*p)).card := by
  have hn := roots_unit hh hu
  have hq : ‖u*p‖ ≠ 1 := by rw [norm_mul,hn,one_mul]; exact ho
  apply card_le_card_of_injOn (u*·) _ (mul_right_injective₀ (unit_ne hn)).injOn
  intro x hx
  obtain ⟨hr,hy⟩ := mem_filter.mp hx
  have ht := Solo.rotate_through hn (through_partner (roots_unit hh hr) ho)
  have hr' := mul_mem_roots hh hu hr
  rw [mem_coe,ends,mem_filter,ht.partner_eq (roots_unit hh hr') hq]
  exact ⟨hr',mul_mem_roots hh hu hy⟩

theorem Chord.second_contact (hp : p≠0) (ho : ‖p‖≠1)
    (ht : Touch p t) (hu : ‖t‖=1) : Touch p (code p/t) ∧ t≠code p/t := by
  have hn := unit_ne hu
  refine ⟨reflected hp hn hn ht,?_⟩
  intro he
  have hd : t^2*conj p = p := by
    rw [sq,(eq_div_iff hn).mp he]
    exact div_mul_cancel₀ _ (by simpa using hp)
  have h : p=t := by
    unfold Touch at ht
    linear_combination (ht-hd)/2
  exact ho (h.symm ▸ hu)

theorem different (hx : Through p x u) (hy : Through p y v)
    (h₁ : y≠x) (h₂ : y≠u) : x*u≠y*v := by
  intro he
  exact mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂) (by
    unfold Through at hx hy
    linear_combination y*hx-y*hy+(1-y*conj p)*he)

def weight (p : ℂ) (U : Finset ℂ) := U.card + (U.filter fun x => partner p x = x).card

theorem double_hits (hh : 0<h) (p : ℂ) : hits h p ⊆ hits (2*h) p := by
  have hd (z) (hz : z∈roots h) : z∈roots (2*h) := by
    rw [mem_roots (by omega : 0<2*h),mul_comm,pow_mul,(mem_roots hh).mp hz,one_pow]
  intro x hx
  obtain ⟨hy,hz,hk⟩ := mem_hits.mp hx
  exact mem_hits.mpr ⟨hd _ hy,hd _ hz,hk⟩

theorem double_weight (hh : 0<h) (p : ℂ) :
    weight p (hits h p) ≤ weight p (hits (2*h) p) :=
  Nat.add_le_add (card_le_card (double_hits hh p))
    (card_le_card (filter_subset_filter _ (double_hits hh p)))

end Cotangent
