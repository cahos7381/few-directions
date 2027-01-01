/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Heights.FreeHeightFlat

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

/-! All attainable normalized limits for positive independent
relative heights and prescribed multiplicities, in the real plane. -/

open Heights RealModel

variable {d s : ℕ} {q : Fin d → ℂ} {m : Option (Fin d) → ℕ} {c : ℝ}

theorem profile_all_iff (hd : 0<d) (hq : Positive q) (hm : ∀ l, 0<m l)
    (hs : ∑ l, m l=s+1) (mark : ℕ → Bool) :
    (∃ U : Finset (ℝ × ℝ), Profile (liftTemplate U) q m ∧
      Tendsto (fun k : ℕ => value d k (Cartesian.leastExcess U k (mark k))) atTop (nhds c)) ↔
      (d=s ∧ c=0) ∨ ∃ r : ℕ, 0<r ∧ r<s ∧ c=cost d r := by
  constructor
  · rintro ⟨U,hU,hl⟩
    simp_rw [Cartesian.least_eq] at hl
    by_cases hf : Fibres.Flat (liftTemplate U)
    · have he := tendsto_nhds_unique hl ((hU.zero_iff hd hq mark).mpr hf)
      exact Or.inl ⟨hU.flat_count hd hq hs hf,by simpa [cost] using he⟩
    obtain ⟨p,z,ha⟩ := hU.full hd hq
    have hc := (hU.total hq).trans hs
    have hr := rank_le ha.toBase hc q
    have hp := ha.positive hf
    have ht : rank (liftTemplate U) p z q<s := by omega
    exact Or.inr ⟨_,hp,ht,tendsto_nhds_unique hl (ha.limit hf mark)⟩
  rintro (⟨he,rfl⟩|⟨r,hr,hr',rfl⟩)
  · obtain ⟨U,hU⟩ := cartesian_lift (vertical_real hq)
    refine ⟨U,?_,?_⟩
    · rw [hU]
      exact vertical_profile hq ((singletons hm hs).mp he)
    simp_rw [Cartesian.least_eq,hU]
    have hu := vertical_profile hq ((singletons hm hs).mp he)
    simpa only [cost,Nat.cast_zero,zero_mul,zero_div] using
      (hu.zero_iff hd hq mark).mpr (vertical_flat q)
  obtain ⟨U,_,_,hu,_,hl⟩ := realize_profile_cartesian hd hq hm hs hr hr'
  exact ⟨U,hu,hl mark⟩

theorem profile_zero_iff (hd : 0<d) (hq : Positive q) (hm : ∀ l, 0<m l)
    (hs : ∑ l, m l=s+1) (mark : ℕ → Bool) :
    (∃ U : Finset (ℝ × ℝ), Profile (liftTemplate U) q m ∧
      Tendsto (fun k : ℕ => value d k (Cartesian.leastExcess U k (mark k))) atTop (nhds 0)) ↔
      ∀ l, m l=1 := by
  rw [profile_all_iff hd hq hm hs,←singletons hm hs]
  constructor
  · rintro (⟨he,_⟩|⟨r,hr,_,he⟩)
    · exact he
    exact (hr.ne (cost_injective hd (show cost d 0=cost d r by simpa [cost] using he))).elim
  exact fun he => Or.inl ⟨he,rfl⟩

end Directions.Critical.ComplexGap.Levels.Free
