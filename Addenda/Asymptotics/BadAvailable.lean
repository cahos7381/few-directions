module

public import Addenda.Asymptotics.BadContact

/-!
# From one available contact to a configuration with one fewer direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

open Chord

def model (h : ℕ) (u x : ℂ) := Twin.config h (point u x)

def available (h : ℕ) (u : ℂ) := roots h \ blocked h (code u)

theorem maximal (hh : 0 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (ht : t ∈ roots h) (hm : ∀ x ∈ roots h, (x*conj (point u t)).re ≤ 1) :
    t ∈ available h u := by
  refine mem_sdiff.mpr ⟨ht,?_⟩
  intro he
  obtain ⟨_,v,hv',_,heq,ht',y,hy,z,hz,hn,hs⟩ := mem_filter.mp he
  obtain ⟨hc,hT,hq⟩ := tangent hh hv hu hp ht
  have he : v = point u t := Moving.axis_inj (roots_unit hh ht) ht' hT hv'
    (norm_pos_iff.mp (zero_lt_one.trans hq)) (heq.trans hc.symm)
  subst v
  exact (hs.oriented hq (roots_unit hh hy) (roots_unit hh hz) hn).elim
    (not_lt.mpr (hm _ hy)) (not_lt.mpr (hm _ hz))

theorem general (hh : 40 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (ht : t ∈ available h u) :
    Hidden.Pair (model h u t) (roots h) (point u t) h := by
  have h₀ : 0 < h := by omega
  obtain ⟨hx,hn⟩ := mem_sdiff.mp ht
  obtain ⟨hc,hd,hq⟩ := tangent h₀ hv hu hp hx
  have hz := norm_pos_iff.mp (zero_lt_one.trans hq)
  apply Spectrum.good hh hv _ hz hq.ne'
  apply Twin.general_opposite h₀ hv hz hq.ne'
  intro y hy z hZ he
  by_contra hne
  exact hn (mem_filter.mpr ⟨hx,point u t,hz,hq.ne',hc,hd,y,hy,z,hZ,hne,
    Twin.secant_of_fan hq.ne' (roots_unit h₀ hy) (roots_unit h₀ hZ) hne he⟩)

theorem new_count (a : Hidden.Pair P (roots h) p h) (hp : code p ∉ roots h)
    (ht : t ∈ roots h) (hc : Touch p t) : (lines P).card = 2*h := by
  have he : Polar.shared h p (roots h) = {t} := by
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      obtain ⟨hr,hd⟩ := Spectrum.shared_full a hx
      by_contra hne
      exact hp ((hd.code_eq hc hne a.nz).symm ▸ mul_mem_roots a.pos hr ht)
    intro e
    subst x
    rw [Polar.mem_shared,Spectrum.both_full a.pos a.even,root_fan a.pos a.even a.off ht]
    exact ⟨ht,t,ht,hc⟩
  have h := Polar.identity a
  rw [he,card_singleton,Spectrum.both_full a.pos a.even,card_roots a.pos,ite_eq_right hp] at h
  omega


theorem build (hh : 40 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h)
    (ht : t ∈ available h u) :
    affineClass (model h u t) ∈ Spectrum.classes (h+2) 4
      (Spectrum.floorCount h + extra (roots h) (code u)) := by
  have a := general hh hv hu hp ht
  have ht' := (mem_sdiff.mp ht).1
  obtain ⟨hc,hd,_⟩ := tangent a.pos hv hu hp ht'
  have hl := new_count a (by rwa [hc]) ht' hd
  exact Spectrum.valid a (by omega) (by rw [Spectrum.full a,hc])

theorem convex (hh : 40 < h) (hv : Even h) (hu : u ≠ 0) (hp : code u ∉ roots h) :
    ∃ t ∈ available h u, innerPoints (model h u t) = ∅ ∧
      affineClass (model h u t) ∈ Spectrum.classes (h+2) 4
        (Spectrum.floorCount h + extra (roots h) (code u)) := by
  have h₀ : 0 < h := by omega
  obtain ⟨t,ht,hm⟩ := summit h₀ hv hu hp
  have ha := maximal h₀ hv hu hp ht hm
  have a := general hh hv hu hp ha
  have he : Solo.External h (point u t) := ⟨h₀,(tangent h₀ hv hu hp ht).2.2⟩
  refine ⟨t,ha,?_,build hh hv hu hp ha⟩
  apply eq_empty_of_forall_notMem
  intro x hx
  rcases mem_union.mp (Hidden.inner_sub he a.gen a.full hx) with h|h
  · exact (hm _ (Twin.mem_arc.mp h).1).not_gt (Twin.mem_arc.mp h).2
  obtain ⟨hr,hp⟩ := Twin.mem_arc.mp h
  exact (hm _ (Moving.neg_root h₀ hv hr)).not_gt (by rwa [neg_mul,←mul_neg,←map_neg])

end Tangencies

end Trace

end Directions
