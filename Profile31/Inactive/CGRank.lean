/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankZero

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Exact fixed-template orders below the logarithmic regime. -/

namespace ComplexGap

namespace Rank

variable {T : Finset Point} {p q : Point} {d j : ℕ}

theorem law_exists (he : External T) (ht : ¬Admissible T) : ∃! d, Law T d := by
  obtain ⟨p,hp⟩ := anchor_exists he
  obtain ⟨d,hd⟩ := classify (family_ex he hp ht)
  have h := law_of_algebraic he hp hd
  exact ⟨d,h,fun _ hj => hj.unique h⟩

theorem anchor_independent (he : External T) (hp : Anchor T p) (hq : Anchor T q)
    (hd : AlgebraicRank (family T p) d) (hj : AlgebraicRank (family T q) j) : d=j :=
  (law_of_algebraic he hp hd).unique (law_of_algebraic he hq hj)

theorem fixed_rank_iff (he : External T) : (∃! d, Law T d) ↔ ¬Admissible T := by
  refine ⟨?_,law_exists he⟩
  rintro ⟨_,h,_⟩ ht
  exact h.no_gap (fixed_template ht)

theorem power_iff (he : External T) :
    (∃! d, PowerLaw T d) ↔ ¬Admissible T ∧ ¬Cyclic T := by
  constructor
  · rintro ⟨d,h,_⟩
    have hu : Law T d := Or.inr h
    exact ⟨fun ht => hu.no_gap (fixed_template ht),fun hz =>
      h.pos.ne' (hu.unique ((zero_iff_cyclic he).mpr hz))⟩
  rintro ⟨ht,hc⟩
  obtain ⟨d,hd,hu⟩ := law_exists he ht
  rcases hd with ⟨rfl,h⟩|h
  · exact (hc ((zero_iff_cyclic he).mp (Or.inl ⟨rfl,h⟩))).elim
  exact ⟨d,h,fun _ hj => hu _ (Or.inr hj)⟩

theorem trichotomy (he : External T) :
    (Admissible T ∧ TemplateGap T ∧ ¬∃ d, Law T d) ∨
    (Cyclic T ∧ FiniteLaw T ∧ ∃! m, Period T m) ∨
    (¬Admissible T ∧ ¬Cyclic T ∧ ∃! d, PowerLaw T d) := by
  by_cases ht : Admissible T
  · have hg := fixed_template ht
    refine Or.inl ⟨ht,hg,?_⟩
    rintro ⟨_,h⟩
    exact h.no_gap hg
  by_cases hc : Cyclic T
  · have hz := (zero_iff_cyclic he).mpr hc
    rcases hz with ⟨_,h⟩|h
    · exact Or.inr (Or.inl ⟨hc,h,cyclic_period he hc⟩)
    exact (Nat.lt_irrefl _ h.pos).elim
  exact Or.inr (Or.inr ⟨ht,hc,(power_iff he).mpr ⟨ht,hc⟩⟩)

end Rank

/-- For every inactive, non-cyclic off-line template the minimum excess has
order $k^{1-1/d}$ for one intrinsic positive integer $d$. The constants depend
only on the fixed template. -/
theorem power_template {T : Finset Point} (he : ∀ z∈T,z.2≠0)
    (ht : ¬Admissible T) (hc : ¬Rank.Cyclic T) :
    ∃ d C : ℕ, 0<d ∧ 0<C ∧
      (∀ p, Rank.Anchor T p → Rank.AlgebraicRank (Rank.family T p) d) ∧
      (∀ A : Finset ℂ, 2≤A.card → A.card^(d-1) ≤ C*(excess A T)^d) ∧
      ∀ k : ℕ, 2≤k → ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
        (excess A T)^d ≤ C*k^(d-1) := by
  obtain ⟨d,h,_⟩ := (Rank.power_iff he).mpr ⟨ht,hc⟩
  obtain ⟨L,hL⟩ := h.lower
  obtain ⟨B,hB⟩ := h.upper
  refine ⟨d,L+B+1,h.pos,by omega,
    fun _ hp => (Rank.algebraic_iff_law he hp).mpr (Or.inr h),?_,?_⟩
  · exact fun A ha => (hL A ha).trans (Nat.mul_le_mul_right _ (by omega))
  intro k hk
  obtain ⟨A,h₀,h₁,hA,hb⟩ := hB k hk
  exact ⟨A,h₀,h₁,hA,hb.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- In the rank-zero case there are bounded-excess examples with the two
marked points at every size. The zero-excess sizes for unmarked sets form
exactly one congruence class. -/
theorem cyclic_template {T : Finset Point} (he : ∀ z∈T,z.2≠0) (hc : Rank.Cyclic T) :
    ∃ C m : ℕ, 0<m ∧
      (∀ k : ℕ, 2≤k → ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧ excess A T ≤ C) ∧
      (∀ k : ℕ, 2≤k → ((∃ A : Finset ℂ, A.card=k ∧ excess A T=0) ↔ m ∣ k-1)) ∧
      ∀ p, Rank.Anchor T p → ∃ U : Finset ℂ, Rank.Rotations (Rank.family T p) U ∧ U.card=m := by
  have hz := (Rank.zero_iff_cyclic he).mpr hc
  have hf : Rank.FiniteLaw T := by
    rcases hz with ⟨_,h⟩|h
    · exact h
    exact (Nat.lt_irrefl _ h.pos).elim
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨m,hm,_⟩ := Rank.cyclic_period he hc
  refine ⟨C,m,hm.1,hC,hm.2,?_⟩
  intro p hp
  obtain ⟨U,hU⟩ := Rank.exists_rotations ((Rank.finite_iff_cyclic he hp).mpr hc).1
  exact ⟨U,hU,(Rank.period_of_generated he hp hz hU).unique hm⟩

end ComplexGap

end Directions.Critical
