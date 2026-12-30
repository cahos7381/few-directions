/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfSingle

/-!
# Two full layers of a common even order
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan

variable {h : ℕ} {z x : ℂ}

def pair (h : ℕ) (z : ℂ) := roots h ∪ Directions.layer h z

structure Full (h : ℕ) (z : ℂ) : Prop where
  big : 8 ≤ h
  even : Even h
  norm : ‖z‖=1
  sq : (z^h)^2≠1

namespace Full

variable (f : Full h z)
include f

theorem pos : 0<h := lt_of_lt_of_le (by decide) f.big

theorem nz : z≠0 := unit_ne f.norm

theorem different : z^h≠1 := fun e => f.sq (by rw [e,one_pow])

theorem unit : Phase.UnitSet (pair h z) :=
  fun _ hx => (mem_union.mp hx).elim (roots_unit f.pos) (layer_unit f.pos f.norm)

theorem size : (pair h z).card=2*h := by
  rw [pair,card_union_of_disjoint (roots_disjoint_layer f.pos f.nz f.different),card_roots f.pos,
    card_layer f.pos f.nz,two_mul]

theorem mem : x∈pair h z ↔ x^h=1 ∨ x^h=z^h := by
  rw [pair,mem_union,mem_roots f.pos,mem_layer f.pos f.nz]

theorem symmetric : LinearBound.SymmetricAtZero (pair h z) := by
  intro x hx
  rwa [f.mem,f.even.neg_pow,←f.mem]

theorem directions : codes (pair h z) = roots h ∪ Directions.layer h z ∪ Directions.layer h (z^2) := by
  have hh := f.pos
  refine Subset.antisymm ?_ ?_
  · intro d hd
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hd
    rw [code_chord (f.unit x hx) (f.unit y hy) hxy,mem_union,mem_union,mem_roots hh,
      mem_layer hh f.nz,mem_layer hh (pow_ne_zero 2 f.nz),f.even.neg_pow,mul_pow,
      ←pow_mul,mul_comm 2 h,pow_mul]
    rcases f.mem.mp hx with a|a <;> rcases f.mem.mp hy with b|b <;>
      simp [a,b,pow_two]
  intro d hd
  have hb := f.big
  have hc (u) (hu : u∈roots h) : z*u∈pair h z := mem_union_right _ (mem_image_of_mem _ hu)
  have hd' (u) (hu : u∈roots h) : u∈pair h z := mem_union_left _ hu
  rcases mem_union.mp hd with hd|hd
  · rcases mem_union.mp hd with hd|hd
    · obtain ⟨u,hu,v,hv,he,e⟩ := exists_pair (by omega) (Moving.neg_root hh f.even hd)
      exact mem_codes.mpr ⟨_,hd' _ hu,_,hd' _ hv,he,
        (code_chord (roots_unit hh hu) (roots_unit hh hv) he).trans (by rw [e,neg_neg])⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    have h₁ := hc _ (one_mem_roots hh)
    rw [mul_one] at h₁
    have h₂ := Moving.neg_root hh f.even hu
    have he : -u ≠ z := fun e => f.different (e ▸ (mem_roots hh).mp h₂)
    exact mem_codes.mpr ⟨_,hd' _ h₂,_,h₁,he,
      (code_chord (roots_unit hh h₂) f.norm he).trans (by ring)⟩
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
  obtain ⟨u,hu,v,hv,he,e⟩ := exists_pair (by omega) (Moving.neg_root hh f.even hw)
  have he' := (mul_right_injective₀ f.nz).ne he
  exact mem_codes.mpr ⟨_,hc _ hu,_,hc _ hv,he',
    (code_chord (f.unit _ (hc _ hu)) (f.unit _ (hc _ hv)) he').trans
      (by rw [mul_mul_mul_comm,e];ring)⟩

theorem count : (codes (pair h z)).card = 3*h := by
  have hh := f.pos
  have hd : Disjoint (roots h ∪ Directions.layer h z) (Directions.layer h (z^2)) := by
    rw [disjoint_union_left]
    refine ⟨roots_disjoint_layer hh (pow_ne_zero _ f.nz)
      (by rw [←pow_mul,mul_comm 2 h,pow_mul];exact f.sq),?_⟩
    refine disjoint_left.mpr (fun x hx hy => ?_)
    have he := ((mem_layer hh f.nz).mp hx).symm.trans
      ((mem_layer hh (pow_ne_zero 2 f.nz)).mp hy)
    rw [←pow_mul,mul_comm 2 h,pow_mul,pow_two] at he
    exact f.different (mul_left_cancel₀ (pow_ne_zero h f.nz) (he.symm.trans (mul_one _).symm))
  rw [f.directions,card_union_of_disjoint hd,card_layer hh (pow_ne_zero 2 f.nz)]
  change (pair h z).card + h=_
  rw [f.size];omega

theorem double : TwoLayers (pair h z) h z := by
  refine ⟨f.mem.mpr (Or.inr rfl),f.different,f.sq,Subset.refl _,
    by rw [f.size];have := f.big;omega,?_,f.count⟩
  rw [f.directions]
  ext d
  simp only [mem_union,mem_roots f.pos,mem_layer f.pos f.nz,mem_layer f.pos (pow_ne_zero 2 f.nz),
    mem_layer f.pos (neg_ne_zero.mpr one_ne_zero),mem_layer f.pos (neg_ne_zero.mpr f.nz),
    mem_layer f.pos (neg_ne_zero.mpr (pow_ne_zero 2 f.nz)),f.even.neg_pow,one_pow]

end Full
end HalfFan

end Directions.BandGap.Lift

