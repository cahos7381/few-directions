module

public import Directions.Arithmetic.Arithmetic28Attainment

/-!
# Matching lower bounds over the specified field

The affine chart defining the field and the Euclidean chart giving the
rotations may differ. We invoke the trace test on actual directions in
the latter chart even when a completed product contains absent labels.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise

namespace Directions.Arithmetic

open Corona Turn Phase Turn.Petals Turn.Critical
variable {K : IntermediateField ℚ ℝ} {P : Finset ℂ} {F : PlaneMap}
  {A H X : Finset ℂˣ} {n m h : ℕ}

theorem six_admissible (K : IntermediateField ℚ ℝ) : Admissible K 6 := by
  let w := exp (2*Real.pi*I/6)
  have hw : IsPrimitiveRoot w 6 := by simpa [w] using isPrimitiveRoot_exp 6 (by decide)
  have hn := hw.ne_zero (by decide)
  have h1 : w^3≠1 := hw.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have h2 : w^2≠1 := hw.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have h3 : (w^3-1)*(w^3+1)=0 := by linear_combination hw.pow_eq_one
  have h4 : (w+1)*(w^2-w+1)=0 := by
    linear_combination (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h1)
  have h5 : w+1≠0 := fun he => h2 (by rw [eq_neg_of_add_eq_zero_left he];norm_num)
  have he := (mul_eq_zero.mp h4).resolve_left h5
  refine ⟨by decide,w,hw,1,K.one_mem,?_⟩
  rw [ofReal_one]
  field_simp
  linear_combination -he

variable [FiniteDimensional ℚ K]

theorem best_five (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] : 4≤best K 5 :=
  Possible.le_best (.inr (.inr ⟨6,six_admissible K,.inl ⟨by decide,by unfold Offset;decide⟩⟩))

theorem field_arithmetic (hn : 3≤n) (hm : n≤m)
    (ht : m+5≤2*n → 2*n≤m+best K n)
    (hf : 6≤n → Odd n → m+4=2*n → 2*n≤m+best K n) :
    2*n≤m+best K n := by
  have := best_three K n
  by_cases h5 : m+5≤2*n
  · exact ht h5
  rcases Nat.even_or_odd n with he|ho
  · have := best_even K (even_iff_two_dvd.mp he)
    omega
  rw [Nat.odd_iff] at ho
  by_cases h : n=5
  · subst n
    have := best_five K
    omega
  by_cases he : m+4=2*n
  · exact hf (by omega) (Nat.odd_iff.mpr ho) he
  omega

theorem full_lower_bound (hp : Over K P) (hF : P.image F = coords A)
    (hu : UnitSet (coords A)) (ha : A.Nonempty) (hall : A*A=restricted A)
    (hm : (lines P).card+4 ≤ 2*P.card) : 2*P.card ≤ (lines P).card+best K P.card := by
  have hn : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have hl : (lines P).card=(A*A).card := by
    rw [card_lines,←card_codes_affine F,hF,card_codes_units hu,hall]
  let H := (A*A).mulStabilizer
  let k := (phases H.card A).card
  have hc : Completion A H (A*H) := ⟨ha,rfl,rfl,by omega⟩
  have he : (lines P).card+H.card=2*(k*H.card) := by
    rw [hl,hc.balance,hc.size]
  have hs : P.card≤k*H.card := hn.le.trans ((card_le_card hc.contain).trans_eq hc.size)
  have hh : 4≤H.card := by omega
  have hx : Exact (codes (P.image F)) H.card := by
    rw [hF,codes_units hu,←hall]
    exact exact_neg (full_order (ha.mul ha))
  have hd := hp.admissible F hh hx.periodic (Subset.refl _) (by
    rw [card_codes_affine,←card_lines]; have := directions_pos (by omega : 1<P.card); omega)
  have hf : Possible K P.card (2*P.card-(lines P).card) := by
    refine .inr (.inr ⟨H.card,hd,.inl ⟨by omega,⟨by omega,k,?_⟩⟩⟩)
    rw [show 2*H.card*k = 2*(k*H.card) by ring]
    omega
  have := hf.le_best
  omega

theorem twin_lower_bound (hp : Over K P) (hF : P.image F=coords A)
    (s : Shell A H X) (hn : 6≤P.card) (ho : Odd P.card) (hm : (lines P).card+4=2*P.card) :
    2*P.card ≤ (lines P).card+best K P.card := by
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have he := s.size_full
  have hh : 4≤H.card := by
    have hi : H.card ≠ 2 := fun he => Nat.not_even_iff_odd.mpr
      (show Odd A.card by rwa [←ha]) (s.small_even he)
    have := s.gap_exact
    omega
  have hx : Exact ((coords (A*A)).image (-·)) H.card := by
    rw [s.period]
    exact exact_neg (full_order (s.nonempty.mul s.nonempty))
  have hd : Admissible K H.card := by
    refine hp.admissible F hh hx.periodic ?_ ?_
    · rw [hF,codes_units s.unit]
      exact image_mono _ (coords_mono (restricted_subset _))
    rw [card_image_of_injective _ neg_injective,card_coords]
    omega
  have hf : Possible K P.card 4 := by
    refine .inr (.inr ⟨H.card,hd,.inr ⟨rfl,⟨s.even,s.odd_factor (by omega)⟩,?_⟩⟩)
    apply (offset_iff (by omega) (by omega)).mpr
    exact ⟨_,s.lower,ha.le.trans ((card_le_card s.contain).trans_eq s.toCompletion.size),
      by rw [←s.factor,he,ha]⟩
  have := hf.le_best
  omega

theorem ellipse_bound (hp : Over K P) (he : OnEllipse P) (hn : 3≤P.card) :
    2*P.card ≤ (lines P).card+best K P.card := by
  obtain ⟨F,A,hF,hu,h₁⟩ := as_circle he (by omega)
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have hl : (lines P).card=(restricted A).card := by
    rw [card_lines,←card_codes_affine F,hF,card_codes_units hu]
  apply field_arithmetic hn (Jet.lower he.general hn)
  · intro hm
    exact full_lower_bound hp hF hu ⟨1,h₁⟩ (Turn.has_all hu (by omega)) (by omega)
  intro hn' ho hm
  rcases (missing A).eq_empty_or_nonempty with h|h
  · have hw : A*A=restricted A :=
      Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) (restricted_subset _)
    exact full_lower_bound hp hF hu ⟨1,h₁⟩ hw hm.le
  exact twin_lower_bound hp hF (EdgeCase.shell ⟨hu,by omega,h⟩) hn' ho hm

theorem conic_bound (hp : Over K P) (hg : General P) (he : OnConic P) (hn : 3≤P.card) :
    2*P.card ≤ (lines P).card+best K P.card := by
  apply field_arithmetic hn (Jet.lower hg hn)
  · intro hm
    exact ellipse_bound hp (conic_ellipse hg he hm) hn
  intro hn' ho hm
  rcases NormalConic.of_onConic hg (by omega) he with h|⟨F,h⟩
  · exact ellipse_bound hp h hn
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  rcases h with h|h
  · have ht : ∀ x∈P.image F, Par x := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact h _ hy
    have := para_lower ht
    rw [←card_lines] at this
    omega
  have h2 : 2 ∣ (P.image F).card := by
    apply hyperbola_even (hg.image_affine F) (by omega) (by omega)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact .inr (h _ hy)
  rw [hc] at h2
  exact (Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h2)).elim

end Directions.Arithmetic
