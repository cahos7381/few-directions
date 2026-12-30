/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Halve
public import CotTrio.OddCase

/-!
# Descent to one of three primitive chords
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Trio

theorem second_tangent (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1) (ht : Through p 1 1)
    (hs : 8 ≤ weight p (ends h p)) (hu : u ∈ roots h)
    (ht₂ : Touch p u) (hne : 1≠u) : p=1+Complex.I ∨ p=1-Complex.I := by
  have h1 := one_mem_roots hh
  have ht₁ : Touch p 1 := ht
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
  rcases eq_or_eq_neg_of_sq_eq_sq u Complex.I (hu2.trans Complex.I_sq.symm) with hi|hi
  · exact Or.inl (by rw [hcen,hi])
  · exact Or.inr (by rw [hcen,hi,sub_eq_add_neg])

theorem reduce (hh : 0<h) (ho : ‖p‖≠1) (ht : Through p 1 1)
    (hn : 6≤((hits h p).erase 1).card) (hf : ∀ x∈hits h p, partner p x=x → x=1) :
    Witness p := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    have hu : partner p 1=1 := ht.partner_eq norm_one ho
    have h1 (m) (hm : 0<m) : 1 ∈ hits m p := by
      rw [mem_hits,hu]
      exact ⟨one_mem_roots hm,one_mem_roots hm,by norm_num⟩
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      have hm : 0<m := by omega
      rcases Nat.even_or_odd m with hm'|hm'
      · have hs := EvenStep.even_coset hh hm' ho ht hn hf
        have hsub : hits (2*m) p ⊆ hits m p := by
          intro x hx
          rw [mem_hits,mem_roots hm,mem_roots hm]
          exact ⟨hs _ hx,hs _ (swap_hit hh ho hx).1,(mem_hits.mp hx).2.2⟩
        exact ih m (by omega) hm (hn.trans (card_le_card (erase_subset_erase _ hsub)))
          (fun _ hx => hf _ (double_hits hm _ hx))
      exact Witt.odd_witness hm' hh ho (h1 _ hh) hu hn
    exact Witt.odd_witness he (by omega) ho (h1 _ (by omega)) hu
      (hn.trans (card_le_card (erase_subset_erase _ (double_hits hh _))))

theorem four_lines (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1) (ht : Through p 1 1)
    (hs : 8 ≤ weight p (ends h p)) (hq : ¬(p=1+Complex.I ∨ p=1-Complex.I)) :
    Witness p := by
  have hf (x) (hx : x∈hits h p) (he : partner p x=x) : x=1 := by
    by_contra hn
    have ht' := hit_chord hh ho hx
    rw [he] at ht'
    exact hq (second_tangent hh hp ho ht hs (mem_hits.mp hx).1 ht' (Ne.symm hn))
  have hsub : ends h p ⊆ hits h p := by
    intro x hx
    obtain ⟨hr,hr'⟩ := mem_filter.mp hx
    refine mem_hits.mpr ⟨hr,hr',fun hd => ?_⟩
    have hx2 : x^2 = Cotangent.code p := (diameter_iff (roots_unit hh hr) hp ho).mp hd
    have hu : Cotangent.code p ∈ roots h := by
      rw [← hx2,pow_two]
      exact mul_mem_roots hh hr hr
    have hu' := Chord.second_contact hp ho (show Touch p 1 from ht) norm_one
    rw [div_one] at hu'
    exact hq (second_tangent hh hp ho ht hs hu hu'.1 hu'.2)
  apply reduce hh ho ht _ hf
  have hsmall : #{x∈ends h p | partner p x=x} ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hy,he'⟩ := mem_filter.mp hy
    rw [hf _ (hsub hx) he,hf _ (hsub hy) he']
  have h1 : 1 ∈ hits h p := by
    rw [mem_hits,ht.partner_eq norm_one ho]
    exact ⟨one_mem_roots hh,one_mem_roots hh,by norm_num⟩
  rw [card_erase_of_mem h1]
  have := card_le_card hsub
  unfold weight at hs
  omega

end Trio

theorem witness_of_three {c : ℝ} (hc : c≠0) (hp : c≠2) (hn : c≠ -2)
    (h3 : 3 ≤ (solutions c).ncard) : Witness (pole c) := by
  let A := (finite hc).toFinset
  have hA : (A:Set _) ⊆ solutions c := by rw [(finite hc).coe_toFinset]
  let d (q : ℚ × ℚ) := q.1.den * q.2.den
  let h := ∏ q ∈ A, d q
  have hh : 0<h := prod_pos fun _ _ => mul_pos (Rat.den_pos _) (Rat.den_pos _)
  have hd (q) (hq : q∈A) : q.1.den ∣ h ∧ q.2.den ∣ h := by
    have hi := dvd_prod_of_mem d hq
    exact ⟨dvd_trans (dvd_mul_right _ _) hi,dvd_trans (dvd_mul_left _ _) hi⟩
  have hs : 8 ≤ weight (pole c) (ends h (pole c)) := by
    apply le_trans _ (endpoint_count hc hh hA hd)
    rw [Set.ncard_eq_toFinset_card _ (finite hc)] at h3
    unfold A
    omega
  exact Trio.four_lines hh (nonzero c) (outside hc) (tangent c) hs
    (fun h => (quarter hc h).elim hp hn)

end Cotangent

