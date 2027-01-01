/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Heights.FreeHeightCoefficients
public import Facets31.FreeSpectrum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! The zero coefficient is attainable on a fixed free height set
exactly when every row is a singleton. -/

open Fibres

variable {d s : ℕ} {q : Fin d → ℂ} {m : Option (Fin d) → ℕ} {T : Finset Point}

theorem singletons (hm : ∀ l, 0<m l) (hs : ∑ l, m l=s+1) :
    d=s ↔ ∀ l, m l=1 := by
  have hu : (∑ _l : Option (Fin d), (1:ℕ))=d+1 := by simp
  constructor
  · intro he
    have hh : (∑ _l : Option (Fin d), (1:ℕ))=∑ l, m l := by rw [hu,hs,he]
    have hv := (sum_eq_sum_iff_of_le (fun l _ => show 1≤m l from hm l)).mp hh
    exact fun l => (hv l (mem_univ _)).symm
  intro h
  have hh := sum_congr (s₁:=univ) rfl (fun l _ => h l)
  rw [hs,hu] at hh
  omega

theorem height_inj {p z : Point} (hp : p∈T) (hz : z∈T)
    (hpz : p.2≠z.2) (hf : Flat T) : Set.InjOn Prod.snd (T:Set Point) := by
  intro x hx y hy he
  change x.2=y.2 at he
  obtain ⟨w,hw,hn⟩ : ∃ w∈T, w.2≠x.2 := by
    by_cases h : p.2=x.2
    · exact ⟨z,hz,fun e => hpz (h.trans e.symm)⟩
    exact ⟨p,hp,h⟩
  have hu := hf x hx y hy w hw
  rw [determinant,←he,sub_self,zero_mul,sub_zero] at hu
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right (sub_ne_zero.mpr hn))).symm he

theorem Profile.flat_count (h : Profile T q m) (hd : 0<d) (hq : Positive q)
    (hs : ∑ l, m l=s+1) (hf : Flat T) : d=s := by
  obtain ⟨_,_,ha⟩ := h.full hd hq
  have hu := card_image_iff.mpr (height_inj ha.first ha.second ha.distinct hf)
  rw [h.count hq,h.total hq,hs] at hu
  omega

def vertical (q : Fin d → ℂ) := univ.image fun l => ((0:ℂ),ordinate q l)

theorem vertical_profile (hq : Positive q) (hm : ∀ l, m l=1) :
    Profile (vertical q) q m := by
  refine ⟨by rw [vertical,image_image];rfl,fun l => ?_⟩
  rw [hm,multiplicity,card_eq_one]
  refine ⟨(0,ordinate q l),?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rw [hq.injective he]
    exact mem_singleton_self _
  intro hz
  rw [mem_singleton.mp hz]
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),rfl⟩

theorem vertical_real (hq : Positive q) : RealModel.RealTemplate (vertical q) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨rfl,hq.real i⟩

theorem vertical_flat (q : Fin d → ℂ) : Flat (vertical q) := by
  intro x hx y hy z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  simp [determinant]

theorem Profile.zero_iff (h : Profile T q m) (hd : 0<d) (hq : Positive q)
    (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => value d k (leastExcess T k (mark k))) atTop (nhds (cost d 0))
      ↔ Flat T := by
  obtain ⟨p,z,ha⟩ := h.full hd hq
  constructor
  · intro hl
    by_contra hn
    have he := cost_injective hd (tendsto_nhds_unique hl (ha.limit hn mark))
    exact (ha.positive hn).ne he
  intro hf
  exact inactive ha.ext (fun ht => Strip.not_flat ht hf) hd mark

end Heights

end Directions.Critical.ComplexGap.Levels.Free
