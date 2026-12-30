module

public import Addenda.Asymptotics.Anti28Normal

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


variable {ι : Type*} [Fintype ι] {p : ι → V} {r : ℕ}

def NearConic (p : ι → V) (r : ℕ) : Prop :=
  ∃ F, Form 2 F ∧ (∃ Y, F Y ≠ 0) ∧
    (univ.filter (fun i => F (p i) ≠ 0)).card < r

/-- If the points carry a nonzero degree-r anti-interpolation and at least
2r+5 lie on one nonzero quadratic, at most r-1 lie elsewhere. -/
theorem HasRows.few_outside {F : V → ℝ} {S : Finset ι}
    (h : HasRows p r) (hg : NoThree p) (hr : 1≤r)
    (hf : Form 2 F) (hn : ∃ Y, F Y ≠ 0) (hz : ∀ i∈S, F (p i)=0)
    (hs : 2*r+4 < S.card) : (univ.filter (fun i => F (p i) ≠ 0)).card < r := by
  have hc : 4<S.card := by omega
  obtain ⟨q,⟨hq⟩⟩ := Frame.standardize hg hc hf hn hz
  obtain ⟨U,j,hN,hj⟩ := hq.params hg hc hz
  exact Param.few_outside (hq.toChart.general hg) hr (hq.toChart.rows h)
    (S:=U) (by omega) j hj (fun i hi => (hq.outside i).mpr (mem_filter.mp hi).2)

/-- Small opposite-value degree forces a single conic with the sharp
number of exceptional points. -/
theorem HasRows.near (h : HasRows p r) (hg : NoThree p) (hr : 1≤r)
    (hs : (r+1)*(3*r-1)<Fintype.card ι) : NearConic p r := by
  by_cases he : r=1
  · subst r
    obtain ⟨F,hF,hv,hN⟩ := h.curve
    exact ⟨F,hF,hN,by simp [hv]⟩
  obtain ⟨d,A,S,hu,hd⟩ := Plane.select hg h.curve hs (by omega)
  have hd' := hd.conic hu h
  subst d
  have hf : Form 2 (Plane.value A) := Form.of_rep hd.form
  refine ⟨_,hf,hd.some_value,h.few_outside hg hr hf hd.some_value hd.vanish ?_⟩
  have hh := hd.many
  omega

/-- Actual construction: one tangent factor, one secant factor for each
exceptional point and arbitrary extra homogeneous factors. -/
theorem NearConic.rows (h : NearConic p r) (hg : NoThree p)
    (hs : r+3 < Fintype.card ι) : HasRows p r := by
  obtain ⟨F,hF,hN,hcard⟩ := h
  let E := univ.filter (fun i => F (p i) ≠ 0)
  let S : Finset ι := univ \ E
  have he : E.card < r := hcard
  have hc : 4<S.card := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ E),card_univ]
    omega
  have hz (i : ι) (hi : i∈S) : F (p i)=0 := by
    by_contra hne
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hne⟩)
  obtain ⟨q,⟨hq⟩⟩ := Frame.standardize hg hc hF hN hz
  obtain ⟨U,j,hU,hj⟩ := hq.params hg hc hz
  have ho (i : ι) : i ∈ E ↔ Param.Outside (q i) := by simp [E,hq.outside]
  obtain ⟨s,t,hs,ht,hst⟩ := one_lt_card_iff.mp (show 1<U.card by omega)
  exact hq.toChart.symm.rows
    (Param.construct (hq.toChart.general hg) ho he (hj s hs) (hj t ht) hst)

/-- Complete criterion for small opposite-value degree on a finite
real projective point set, with no hypothesis on its direction set. -/
theorem criterion (hg : NoThree p) (hr : 1≤r) (hs : (r+1)*(3*r-1)<Fintype.card ι) :
    HasRows p r ↔ NearConic p r := by
  have h := Nat.mul_le_mul_left (r+1) (show 2≤3*r-1 by omega)
  exact ⟨fun hh => hh.near hg hr hs,fun hh => hh.rows hg (by omega)⟩

/-- Same result with the conic represented as an ordinary polynomial in
three variables. -/
theorem criterion_polynomial (hg : NoThree p) (hr : 1≤r)
    (hs : (r+1)*(3*r-1)<Fintype.card ι) :
    HasRows p r ↔ ∃ A : Ring3, A.IsHomogeneous 2 ∧ A ≠ 0 ∧
      (univ.filter (fun i => MvPolynomial.eval (p i) A ≠ 0)).card < r := by
  rw [criterion hg hr hs]
  constructor
  · rintro ⟨F,hF,⟨Y,hY⟩,hc⟩
    obtain ⟨A,hA,he⟩ := hF.represent
    exact ⟨A,hA,fun ha => hY (by rw [←he,ha,map_zero]),by simpa only [he]⟩
  rintro ⟨A,hA,ha,hc⟩
  refine ⟨_,Form.of_rep hA,?_,hc⟩
  by_contra! hn
  exact ha (MvPolynomial.funext fun X => (hn X).trans (map_zero (MvPolynomial.eval X)).symm)

end Directions.Anti

