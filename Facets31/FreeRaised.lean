/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeBend
public import Facets31.FreeHeightRealize

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

open GrowthTypes
variable {b : Bool} {s t : ℕ} {C : ℝ} {u : ℕ → ℕ}

open RealModel
variable {U : Finset (ℝ × ℝ)}

theorem lift_heights (U : Finset (ℝ × ℝ)) :
    (heights (liftTemplate U)).card=(U.image Prod.snd).card := by
  have he : heights (liftTemplate U)=(U.image Prod.snd).image Complex.ofReal := by
    rw [heights,liftTemplate,image_image,image_image]
    rfl
  rw [he,card_image_of_injective _ Complex.ofReal_injective]

theorem coefficients (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (hr : r<s) :
    ∃ T : Finset Point, T.card=s+1 ∧ (heights T).card=d+1 ∧
      RealTemplate T ∧ (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ limitAt T d r := by
  by_cases he : r=0
  · subst r
    exact ⟨bent d s,bent_card d s,bent_heights hh,(bent_real d s).1,
      (bent_real d s).2,bent_admissible hd hs,bent_zero hd hs hh⟩
  obtain ⟨T,p,z,q,hc,hhg,ht,hp,hf,hn,hv⟩ := realize_heights hd hh (Nat.pos_of_ne_zero he) hr
  rw [←hv]
  exact ⟨T,hc,hhg,ht,hp,hf.admissible hn,hf.limit hn⟩

theorem raised_coefficients (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (hr : r<s) :
    ∃ U : Finset (ℝ × ℝ), U.card=s+1 ∧ (U.image Prod.snd).card=d+1 ∧
      Cartesian.Raised U ∧ limitAt (liftTemplate U) d r := by
  obtain ⟨T,hc,hg,ht,hp,ha,hl⟩ := coefficients hd hs hh hr
  obtain ⟨U,rfl⟩ := cartesian_lift ht
  rw [lift_card] at hc
  rw [lift_heights] at hg
  exact ⟨U,hc,hg,Cartesian.raised_iff.mpr ⟨hp,ha⟩,hl⟩

theorem raised_spectrum (hd : 1≤d) (hs : 2≤s) (hh : d≤s) (mark : ℕ → Bool) (a : ℝ) :
    (∃ U : Finset (ℝ × ℝ), U.card=s+1 ∧ (U.image Prod.snd).card=d+1 ∧ Cartesian.Raised U ∧
      Tendsto (fun k : ℕ => value d k (Cartesian.leastExcess U k (mark k))) atTop (nhds a)) ↔
      ∃ r : ℕ,r<s ∧ a=cost d r := by
  constructor
  · rintro ⟨U,hc,hhg,ht,hl⟩
    obtain ⟨r,⟨hr,hu⟩,_⟩ := height_spectrum (Cartesian.raised_iff.mp ht).2.external
      ((lift_card U).trans hc) (by omega) ((lift_heights U).trans hhg).le hd
    simp_rw [Cartesian.least_eq] at hl
    exact ⟨r,hr,tendsto_nhds_unique hl (hu mark)⟩
  rintro ⟨r,hr,rfl⟩
  obtain ⟨U,hc,hhg,ht,hl⟩ := raised_coefficients hd hs hh hr
  refine ⟨U,hc,hhg,ht,?_⟩
  simp_rw [Cartesian.least_eq]
  exact hl mark


end Free

end Levels

end ComplexGap

end Directions.Critical
