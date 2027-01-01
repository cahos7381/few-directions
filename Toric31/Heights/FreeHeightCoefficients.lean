/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Heights.FreeHeightFull
public import Facets31.FreeRealSpectrum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

/-! With any fixed positive multiplicities, the full positive
coefficient spectrum already occurs among templates with the largest
possible number of internal directions. -/

open Heights RealModel

variable {d s : ℕ} {q : Fin d → ℂ} {m : Option (Fin d) → ℕ}
  {T : Finset Point} {c : ℝ}

theorem Heights.Profile.range (h : Profile T q m) (hd : 0<d) (hq : Positive q)
    (hs : ∑ l, m l=s+1) (hs' : 2≤s) (he : DistinctCross T) :
    ∃ r : ℕ, 0<r ∧ r<s ∧ ∀ mark : ℕ → Bool,
      Tendsto (fun k : ℕ => value d k (Fibres.leastExcess T k (mark k)))
        atTop (nhds (cost d r)) := by
  obtain ⟨p,z,hf⟩ := h.full hd hq
  have hc := (h.total hq).trans hs
  have hn := he.nonflat (by omega) hf.first hf.second hf.distinct
  have hr := rank_le hf.toBase hc q
  exact ⟨_,hf.positive hn,by omega,hf.limit hn⟩

theorem realize_profile_cartesian (hd : 0<d) (hq : Positive q) (hm : ∀ l, 0<m l)
    (hs : ∑ l, m l=s+1) {r : ℕ} (hr : 0<r) (hr' : r<s) :
    ∃ U : Finset (ℝ × ℝ), U.card=s+1 ∧ (∀ w∈U, 0<w.2) ∧
      Profile (liftTemplate U) q m ∧
      2*(Cartesian.slopes U).card+(∑ l,(m l)^2)=(s+1)^2+(if d<s then 2 else 0) ∧
      ∀ mark : ℕ → Bool,
        Tendsto (fun k : ℕ => value d k (Cartesian.leastExcess U k (mark k)))
          atTop (nhds (cost d r)) := by
  obtain ⟨T,p,z,hc,_,ht,hp,hf,hn,he,_,hu,_,hd',_⟩ :=
    realize_profile_distinct hd hq m hm hs hr hr'
  obtain ⟨U,rfl⟩ := cartesian_lift ht
  rw [liftTemplate,card_image_of_injective _ liftPoint_injective] at hc
  rw [Cartesian.slopes_card] at hd'
  refine ⟨U,hc,fun w hw => hp _ (mem_image_of_mem _ hw),hu,hd',fun mark => ?_⟩
  simp_rw [Cartesian.least_eq,←he]
  exact hf.limit hn mark

theorem profile_spectrum_iff (hd : 0<d) (hq : Positive q) (hm : ∀ l, 0<m l)
    (hs : ∑ l, m l=s+1) (hs' : 2≤s) (mark : ℕ → Bool) :
    (∃ U : Finset (ℝ × ℝ), Profile (liftTemplate U) q m ∧
      2*(Cartesian.slopes U).card+(∑ l,(m l)^2)=(s+1)^2+(if d<s then 2 else 0) ∧
      Tendsto (fun k : ℕ => value d k (Cartesian.leastExcess U k (mark k))) atTop (nhds c)) ↔
      ∃ r : ℕ, 0<r ∧ r<s ∧ c=cost d r := by
  constructor
  · rintro ⟨U,hU,he,hl⟩
    rw [←Cartesian.slopes_card] at he
    obtain ⟨r,hr,hr',hh⟩ := hU.range hd hq hs hs' ((hU.sharp hq hs).mp he)
    simp_rw [Cartesian.least_eq] at hl
    exact ⟨r,hr,hr',tendsto_nhds_unique hl (hh mark)⟩
  rintro ⟨r,hr,hr',rfl⟩
  obtain ⟨U,_,_,hp,he,hl⟩ := realize_profile_cartesian hd hq hm hs hr hr'
  exact ⟨U,hp,he,hl mark⟩

end Directions.Critical.ComplexGap.Levels.Free
