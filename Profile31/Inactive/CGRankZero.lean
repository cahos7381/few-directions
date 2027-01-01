/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankUnique

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A coordinate criterion for rank zero and the intrinsic period. -/

namespace ComplexGap

namespace Rank

variable {T : Finset Point} {p z w : Point} {S : Finset Chart}
  {U V : Finset ℂ} {c : ℂ} {d k m n : ℕ}

/-- A fixed template on a line meeting the baseline, with torsion height ratios. -/
def Cyclic (T : Finset Point) : Prop :=
  (∀ z∈T, ∀ w∈T, ∃ m : ℕ, 0<m ∧ (z.2/w.2)^m=1) ∧
    ∃ c a : ℂ, ∀ z∈T, z.1=c+a*z.2

theorem finite_iff_cyclic (he : External T) (hp : Anchor T p) :
    FiniteCase (family T p) ↔ Cyclic T := by
  constructor
  · rintro ⟨ht,c,hc⟩
    refine ⟨?_,c,-((c-p.1)/p.2),?_⟩
    · intro z hz w hw
      obtain ⟨U,hU⟩ := exists_rotations ht
      have ha : p.2/z.2∈U := hU.gen (g:=chart p z) (mem_image_of_mem _ hz)
      have hb : p.2/w.2∈U := hU.gen (g:=chart p w) (mem_image_of_mem _ hw)
      have h₀ := hp.1
      have h₁ := he z hz
      have h₂ := he w hw
      have hu : z.2/w.2 = (p.2/w.2)*(p.2/z.2)⁻¹ := by field_simp
      rw [hu]
      exact hU.order (hU.mul hb (hU.inverse ha))
    intro z hz
    rw [through_center he hp hc hz]
    ring
  rintro ⟨ht,c,a,ha⟩
  rcases hp.2 with hp'|hp'
  · constructor
    · intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact ht _ hp' _ hz
    refine ⟨c,?_⟩
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    have h₁ := he z hz
    simp only [act,chart,ha p hp',ha z hz]
    field_simp
    ring
  refine ⟨?_,c,?_⟩ <;> simp [Periodic,CommonCenter,family,hp']

theorem zero_iff_finite (he : External T) (hp : Anchor T p) :
    Law T 0 ↔ FiniteCase (family T p) := by
  rw [←algebraic_iff_law he hp]
  refine ⟨fun h => ?_,.finite⟩
  rcases h.order with ⟨_,h⟩|h
  · exact h
  exact (Nat.lt_irrefl _ h.1).elim

theorem zero_iff_cyclic (he : External T) : Law T 0 ↔ Cyclic T := by
  obtain ⟨p,hp⟩ := anchor_exists he
  exact (zero_iff_finite he hp).trans (finite_iff_cyclic he hp)

def Period (T : Finset Point) (m : ℕ) : Prop :=
  0<m ∧ ∀ k : ℕ, 2≤k → ((∃ A : Finset ℂ, A.card=k ∧ excess A T=0) ↔ m ∣ k-1)

theorem Period.unique (h : Period T m) (h' : Period T n) : m=n := by
  have hm := h.1
  have hn := h'.1
  apply Nat.dvd_antisymm
  · have hv := (h.2 (n+1) (by omega)).mp ((h'.2 _ (by omega)).mpr (by simp))
    simpa using hv
  have hv := (h'.2 (m+1) (by omega)).mp ((h.2 _ (by omega)).mpr (by simp))
  simpa using hv

theorem period_of_generated (he : External T) (hp : Anchor T p) (hz : Law T 0)
    (h : Rotations (family T p) U) : Period T U.card := by
  obtain ⟨_,c,hc⟩ := (zero_iff_finite he hp).mp hz
  exact ⟨card_pos.mpr ⟨1,h.one⟩,fun k hk => exact_period he hp hc h hk⟩

theorem cyclic_period (he : External T) (hz : Cyclic T) : ∃! m, Period T m := by
  obtain ⟨p,hp⟩ := anchor_exists he
  obtain ⟨U,hU⟩ := exists_rotations ((finite_iff_cyclic he hp).mpr hz).1
  have hm := period_of_generated he hp ((zero_iff_cyclic he).mpr hz) hU
  exact ⟨_,hm,fun _ h' => h'.unique hm⟩

end Rank

end ComplexGap

end Directions.Critical
