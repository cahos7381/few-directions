/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniStart

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {f : ℤ → ℝ}

namespace MiniContext

variable (H : C.MiniContext) (F : C.Coefficients f)
include H F

theorem pair (i : ℤ) : 1 < f i * f (i+1) ∧ Five (f i) 1 (f (i+1)) 1 :=
  H.a_pair (F.rel _) (F.rel _)

/-- At order four the fourth successor is exactly antipodal. -/
theorem triple (i : ℤ) :
    0 ≤ f i * f (i+1) * f (i+2) - f i - f (i+2) ∧
    (4 < C.s → 0 < f i * f (i+1) * f (i+2) - f i - f (i+2)) := by
  have he : det (C.p i) (C.p (i+4)) =
      (f i * f (i+1) * f (i+2) - f i - f (i+2)) * det (C.p i) (C.p (i+1)) := by
    rw [(F.rel (i+2)).step2,(F.rel (i+1)).step,F.rel i]
    simp only [det_sub_right,det_smul_right,det_self]
    ring
  have h (hs : 4 < C.s) : 0 < f i * f (i+1) * f (i+2) - f i - f (i+2) := by
    apply pos_of_mul_pos_left _ (C.adj_pos i).le
    rw [←he]
    exact C.order _ _ (by omega) (by omega)
  refine ⟨?_,h⟩
  rcases H.low.eq_or_lt with hs|hs
  · rw [show i+4=i+(C.s:ℤ) by omega,C.turn,det_neg_right,det_self,neg_zero] at he
    exact le_of_eq ((mul_eq_zero.mp he.symm).resolve_right (C.adj_pos i).ne').symm
  exact (h hs).le

theorem lower (i : ℤ) : 1 ≤ f (i+1) := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := H.pair F i
  obtain ⟨h₃,h₄⟩ := H.pair F (i+1)
  rw [show i+1+1=i+2 by omega] at h₃ h₄
  have ha := h₂.small_second h₁ (F.pos _) h
  have hc := h₄.flip.small_second (by rwa [mul_comm]) (F.pos _) h
  have he : f (i+2) = f i := by
    apply mul_right_cancel₀ (F.pos (i+1)).ne'
    linarith
  have ht := (H.triple F i).1
  rw [he] at ht
  linarith [congrArg (· * f i) ha]

theorem one_le (i : ℤ) : 1 ≤ f i := by
  simpa only [sub_add_cancel] using H.lower F (i-1)

variable (M : MiniStarts) (hn : ¬C.MiniConclusion)
include M hn

theorem no_large_unit (h : 2 < f i) (hu : f (i+1) = 1) : False := by
  exact hn (H.by_large_unit M F.all_a (i:=i)
    ⟨F.rel _,by simpa only [hu] using F.rel (i+1)⟩ h)

theorem large_stays (h : 2 < f i) (n : ℕ) : 2 < f (i+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc]
    rcases (H.one_le F (i+n+1)).eq_or_lt with hu|hu
    · exact (H.no_large_unit F M hn ih hu.symm).elim
    rwa [←(H.pair F (i+n)).2.equal_of_large (by linarith) hu]

theorem unit (i : ℤ) (hu : f (i+1) = 1) : C.s = 4 ∧ C.AA i 2 1 := by
  have h₁ : f i ≤ 2 := le_of_not_gt (fun h => H.no_large_unit F M hn h hu)
  have h₂ : f (i+2) ≤ 2 := by
    by_contra! he
    have hs := C.two
    have hh := H.large_stays F M hn he (C.s-1)
    rw [show i+2+((C.s-1:ℕ):ℤ)=i+1+C.s by omega,F.period (i+1),hu] at hh
    linarith
  obtain ⟨ht,hv⟩ := H.triple F i
  rw [hu,mul_one] at ht hv
  have ha := mul_le_mul_of_nonneg_right h₁ (F.pos (i+2)).le
  have hb := mul_le_mul_of_nonneg_left h₂ (F.pos i).le
  have he : f i = 2 := by
    apply h₁.eq_of_not_lt
    intro hh
    linarith [mul_lt_mul_of_pos_right hh (F.pos (i+2))]
  have hs : C.s = 4 := by
    symm
    apply H.low.eq_of_not_lt
    intro hg
    linarith [hv hg]
  exact ⟨hs,by simpa only [he] using F.rel i,by simpa only [hu] using F.rel (i+1)⟩

omit M hn in
theorem constant (hh : ∀ i, 1 < f i) (i : ℤ) : f i = f 0 := by
  have e (j : ℤ) : f j = f (j+1) :=
    (H.pair F _).2.equal_of_large (hh _) (hh _)
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (e _).symm.trans ih
  | pred n ih =>
    rw [e (- (n:ℤ)-1),sub_add_cancel]
    exact ih

omit F hn in
theorem reduce : C.MiniConclusion ∨
    (∃ a : ℝ, 0 < a ∧ ∀ i : ℤ, C.p (i+2) = a • C.p (i+1) - C.p i) ∨
    (C.s=4 ∧ ∃ i, C.AA i 2 1) := by
  by_cases h : C.MiniConclusion
  · exact Or.inl h
  have ha : C.AllA := Classical.byContradiction fun he => h (H.by_descending M he)
  let g (i : ℤ) := (ha i).choose
  have G : C.Coefficients g :=
    ⟨fun i => (ha i).choose_spec.1,fun i => (ha i).choose_spec.2⟩
  by_cases hh : ∀ i, 1 < g i
  · refine Or.inr (Or.inl ⟨g 0,G.pos _,?_⟩)
    intro i
    rw [G.rel i,H.constant G hh i,one_smul]
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  obtain ⟨hs,he⟩ := H.unit G M h (i-1) (by rw [sub_add_cancel];exact hi.antisymm (H.one_le G _))
  exact Or.inr (Or.inr ⟨hs,i-1,he⟩)

end MiniContext

end IndexedSpokes

end Directions.Critical
