/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfCubicRed

/-!
# The signed square action on separated output residues
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {m : ℕ} {F : Form} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}

def gal (σ : ℂ ≃+* ℂ) (F : Form) : Form := ⟨σ F.a,σ F.b,σ F.c,σ F.d⟩

theorem gal_proper (σ : ℂ ≃+* ℂ) (h : F.Proper) : (gal σ F).Proper := by
  unfold Form.Proper gal
  simp only [←map_mul]
  exact fun he => h (σ.injective he)

theorem gal_holds (σ : ℂ ≃+* ℂ) {x y : ℂ} (h : F.Holds x y) :
    (gal σ F).Holds (σ x) (σ y) := by
  unfold Form.Holds at h
  simpa only [Form.Holds,gal,map_mul,map_add] using congrArg σ h

structure Frame (v : Valuation ℂ Γ) (T : Finset ι) (X Y : ι → ℂ) (m : ℕ) : Prop where
  odd : Odd m
  two : v 2=1
  hi : Set.InjOn X ↑T
  hj : Set.InjOn (red v ∘ Y) ↑T
  hx : ∀ i∈T,X i∈roots (2*m)
  hy : ∀ i∈T,Y i∈roots (2*m)
  close : ∀ i∈T,∀ j∈T,v (X i-X j)<1
  common : ∀ i∈T,∀ j∈T,X i^m=X j^m
  graph : ∃ F : Form,F.Proper ∧ ∀ i∈T,F.Holds (X i) (Y i)

namespace Frame

variable (h : Frame v T X Y m)
include h

theorem pos : 0<2*m := by have := h.odd.pos;omega

theorem ux {i} (hi : i∈T) : v (X i)=1 := valroot v h.pos (h.hx _ hi)

theorem uy {i} (hi : i∈T) : v (Y i)=1 := valroot v h.pos (h.hy _ hi)

theorem graphs : ∃ G : Form,G.Proper ∧
    ∀ i∈T,G.Holds (X i^(m+2)) (Y i^(m+2)) := by
  obtain ⟨F,hf,he⟩ := h.graph
  obtain ⟨σ,hσ⟩ := power_galois h.pos (twice_coprime h.odd)
  exact ⟨gal σ F,gal_proper σ hf,fun i hi => by
    rw [←hσ _ (h.hx _ hi),←hσ _ (h.hy _ hi)];exact gal_holds σ (he _ hi)⟩

theorem moved : Frame v T (fun i => X i^(m+2)) (fun i => Y i^(m+2)) m := by
  have root {x : ℂ} (hx : x∈roots (2*m)) : x^(m+2)∈roots (2*m) := by
    rw [mem_roots h.pos,←pow_mul,mul_comm,pow_mul,(mem_roots h.pos).mp hx,one_pow]
  refine ⟨h.odd,h.two,?_,?_,fun _ hi => root (h.hx _ hi),fun _ hi => root (h.hy _ hi),?_,?_,h.graphs⟩
  · exact fun _ hi _ hj he => h.hi hi hj
      (Polar.injective_power h.pos (twice_coprime h.odd) (h.hx _ hi) (h.hx _ hj) he)
  · intro i hi j hj he
    have hn := red_unit (h.uy hj)
    have hp (i) (hi : i∈T) : red v (Y i)^(2*m)=1 := by
      rw [←red_pow (h.uy hi),(mem_roots h.pos).mp (h.hy _ hi),red_one]
    change red v (Y i^(m+2))=red v (Y j^(m+2)) at he
    rw [red_pow (h.uy hi),red_pow (h.uy hj)] at he
    apply h.hj hi hj
    change red v (Y i)=red v (Y j)
    exact (div_eq_one_iff_eq hn).mp ((pow_eq_one_iff_of_coprime (twice_coprime h.odd)).mp
      ⟨by rw [div_pow,he,div_self (pow_ne_zero _ hn)],by rw [div_pow,hp i hi,hp j hj,div_one]⟩)
  · intro i hi j hj
    rw [←red_eq (valroot v h.pos (root (h.hx _ hi))).le
      (valroot v h.pos (root (h.hx _ hj))).le,red_pow (h.ux hi),red_pow (h.ux hj),
      (red_eq (h.ux hi).le (h.ux hj).le).mpr (h.close _ hi _ hj)]
  intro i hi j hj
  rw [←pow_mul,←pow_mul,mul_comm,pow_mul,pow_mul,h.common _ hi _ hj]

theorem ratio {i j k l : ι} (hi : i∈T) (hj : j∈T) (hk : k∈T) (hl : l∈T)
    (hil : i≠l) (hjk : j≠k) :
    Ratio (red v (Y i)) (red v (Y j)) (red v (Y k)) (red v (Y l))
      (red v (Y i^(m+2))) (red v (Y j^(m+2))) (red v (Y k^(m+2))) (red v (Y l^(m+2))) := by
  obtain ⟨F,hf,he⟩ := h.graph
  obtain ⟨G,hg,hg'⟩ := h.graphs
  have hs := Sign.ne (Polar.half_sign h.odd.pos (h.hx _ hi))
  have hp (j) (hj : j∈T) : G.Holds (X i^m*X j^2) (Y j^(m+2)) := by
    rw [h.common _ hi _ hj,←pow_add];exact hg' j hj
  exact ratio_red h.two hf hg hs (he _ hi) (he _ hj) (he _ hk) (he _ hl)
    (hp _ hi) (hp _ hj) (hp _ hk) (hp _ hl) (fun e => hil (h.hi hi hl e))
    (fun e => hjk (h.hi hj hk e)) (h.ux hi) (h.ux hj) (h.ux hk) (h.ux hl)
    (h.uy hi) (h.uy hj) (h.uy hk) (h.uy hl) (h.moved.uy hi) (h.moved.uy hj)
    (h.moved.uy hk) (h.moved.uy hl) (h.close _ hi _ hj) (h.close _ hi _ hk) (h.close _ hi _ hl)

end Frame
end Residue
end HalfFan

end Directions.BandGap.Lift

