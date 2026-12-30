/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotFour

/-!
# Five contact lines force a right angle and common order divisible by 24
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Tangent

theorem normalized (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1) (ht : Through p 1 1)
    (hs : 8 < weight p (ends h p)) :
    (p = 1+Complex.I ∨ p = 1-Complex.I) ∧ 24 ∣ h := by
  have h1 := one_mem_roots hh
  have hfix : partner p 1 = 1 := ht.partner_eq norm_one ho
  have hhit : 1 ∈ hits h p := by rw [mem_hits,hfix];exact ⟨h1,h1,by norm_num⟩
  have hsmall := tangent_four hh hp ho hhit hfix
  have hdiam : ¬ ends h p ⊆ hits h p := by
    intro hbad
    exact hs.not_ge ((Nat.add_le_add (card_le_card hbad)
      (card_le_card (filter_subset_filter _ hbad))).trans hsmall)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hdiam
  obtain ⟨hr,hr'⟩ := mem_filter.mp hx
  have hd : partner p x = -x := by
    by_contra hn
    exact hx' (mem_hits.mpr ⟨hr,hr',hn⟩)
  have hx2 : x^2 = Cotangent.code p := (diameter_iff (roots_unit hh hr) hp ho).mp hd
  let u := Cotangent.code p
  have hu : u ∈ Cotangent.roots h := by
    rw [show u = x^2 from hx2.symm,pow_two]
    exact mul_mem_roots hh hr hr
  have ht₁ : Touch p 1 := ht
  have hu' := Chord.second_contact hp ho ht₁ norm_one
  rw [div_one] at hu'
  have ht₂ : Touch p u := hu'.1
  have hne : 1 ≠ u := hu'.2
  have hnt : #({y ∈ hits h p | partner p y = y}) < (hits h p).card := by
    have htT := tangent_bound ho (T:=ends h p) (fun _ h => roots_unit hh (mem_filter.mp h).1)
    have htE := tangent_bound ho (T:=hits h p) (fun _ h => roots_unit hh (mem_hits.mp h).1)
    have hg := ends_gap hh hp ho
    unfold weight at hs
    omega
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card hnt
  have hn : y ≠ partner p y := fun he => hy' (mem_filter.mpr ⟨hy,he.symm⟩)
  obtain ⟨hy₁,hy₂,hy₃⟩ := mem_hits.mp hy
  have hsec := hit_chord hh ho hy
  have hdich := (ht₁.dichotomy ht₂ hne hsec hn hh h1 hu hy₁ hy₂).resolve_left
    (fun h => hy₃ ((neg_eq_iff_eq_neg.mpr h).symm))
  have hu2 : u^2 = -1 := by linear_combination hdich.1
  have hcen : p=1+u := by
    have hnz : 1+u≠0 := by
      intro he
      have : (2:ℂ)=0 := by linear_combination (1-u)*he + hu2
      norm_num at this
    apply mul_left_cancel₀ hnz
    linear_combination ht₁.centre_eq ht₂ hne - hu2
  have hx4 : x^4 = -1 := by rw [show x^4=(x^2)^2 by ring,hx2]; exact hu2
  have hx8 : orderOf x ∣ 8 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show x^8=(x^4)^2 by ring,hx4];norm_num)
  have hx4' : ¬ orderOf x ∣ 4 := by
    rw [orderOf_dvd_iff_pow_eq_one,hx4]
    norm_num
  have hnum : ∀ k : ℕ, k ≤ 8 → k ∣ 8 → ¬ k ∣ 4 → k = 8 := by decide
  have h8 : 8 ∣ h := by
    rw [← hnum _ (Nat.le_of_dvd (by decide) hx8) hx8 hx4']
    exact orderOf_dvd_iff_pow_eq_one.mpr ((mem_roots hh).mp hr)
  have he : Even h := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣8) h8)
  have h3 : 3 ∣ h := by
    have hy4 : (partner p y)^2 = (u*y)^2 := by rw [mul_pow,hu2];linear_combination hdich.2
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hy4 with heq|heq
    · rw [heq] at hsec
      exact Twin.third_dvd hh he hy₁ ((Twin.quarter_secant hu2 ht₁ ht₂ hne).mp hsec)
    · have heq' : u*partner p y = y := by rw [heq];linear_combination -y*hu2
      have hsec' := hsec.swap
      have hsec'' : Through p (partner p y) (u*partner p y) := by rw [heq'];exact hsec'
      exact Twin.third_dvd hh he hy₂ ((Twin.quarter_secant hu2 ht₁ ht₂ hne).mp hsec'')
  refine ⟨?_, (by decide : Nat.Coprime 3 8).mul_dvd_of_dvd_of_dvd h3 h8⟩
  rcases eq_or_eq_neg_of_sq_eq_sq u Complex.I (hu2.trans Complex.I_sq.symm) with hi|hi
  · exact Or.inl (by rw [hcen,hi])
  · exact Or.inr (by rw [hcen,hi,sub_eq_add_neg])

end Tangent

end Cotangent
