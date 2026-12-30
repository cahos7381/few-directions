/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfPentagon

/-!
# A scale-invariant classification for five expanding torsion pairs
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
    {m : ℕ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {F : Form}

def Pentagonal (v : Valuation ℂ Γ) (T : Finset ι) (X Y : ι → ℂ) (F : Form) : Prop :=
  ∃ (x y w u b : ℂ) (d : ℕ),
    x≠0 ∧ y≠0 ∧ IsPrimitiveRoot w 3 ∧ 0<d ∧ Nat.Coprime 6 d ∧ u∈roots d ∧
    u≠1 ∧ v (u-1)<1 ∧ (b=u ∨ b=u⁻¹) ∧ F.Holds (-x) (-y) ∧
    T.image (fun i => (X i/x,Y i/y))=pentagon w u b

theorem Pentagonal.opposite (p : Pentagonal v T X Y F) :
    ∃ i∈T,F.Holds (-X i) (-Y i) := by
  obtain ⟨x,y,w,u,b,_,hx,hy,_,_,_,_,_,_,_,ho,he⟩ := p
  have hp : (1,1)∈T.image (fun i => (X i/x,Y i/y)) := by rw [he];simp [pentagon]
  obtain ⟨i,hi,h⟩ := mem_image.mp hp
  simp only [Prod.mk.injEq,div_eq_one_iff_eq hx,div_eq_one_iff_eq hy] at h
  exact ⟨i,hi,by rw [h.1,h.2];exact ho⟩

theorem Pentagonal.undo {a b : ℂ} (ha : a≠0) (hb : b≠0)
    (p : Pentagonal v T (fun i => a*X i) (fun i => b*Y i) (F.scale a⁻¹ b⁻¹)) :
    Pentagonal v T X Y F := by
  obtain ⟨x,y,w,u,t,d,hx,hy,hw,hd,hc,hu,hn,hv,ht,ho,he⟩ := p
  refine ⟨a⁻¹*x,b⁻¹*y,w,u,t,d,mul_ne_zero (inv_ne_zero ha) hx,mul_ne_zero (inv_ne_zero hb) hy,
    hw,hd,hc,hu,hn,hv,ht,?_,?_⟩
  · rwa [Form.scale_iff,mul_neg,mul_neg] at ho
  rw [←he]
  apply image_congr
  intro i _
  exact Prod.ext (by dsimp;field_simp) (by dsimp;field_simp)

theorem Frame.pentagonal (h : Frame v T X Y m) (hf : F.Proper)
    (hg : ∀ i∈T,F.Holds (X i) (Y i)) (hc : T.card=5)
    (hp : (halfClass T Y m 1).card≤3) (hn : (halfClass T Y m (-1)).card≤3) :
    Pentagonal v T X Y F := by
  obtain ⟨d,A,B,hA,hB,hv,s⟩ := h.normal hf hg hc (h.five_sixth hp hn hc)
  have hw := Complex.isPrimitiveRoot_exp 3 (by decide)
  generalize he : Complex.exp _=w at hw
  obtain ⟨a,b,c,x,y,z,l,r,p⟩ := s.diagram hw
  obtain ⟨u,t,hu,hn,ht,ho,h₀⟩ := p.shape s
  have hx := mul_ne_zero hA (unit_ne (roots_unit s.pos p.center.input))
  have ha := mul_ne_zero hB (unit_ne (roots_unit s.pos p.center.direct))
  refine ⟨A*x,B*a,w,u,t,d,hx,ha,hw,s.pos,s.coprime,hu,hn,hv _ hu,ht,?_,?_⟩
  · rwa [Form.scale_iff,mul_neg,mul_neg] at ho
  symm
  apply eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨i,hi,hx',ha'⟩ := h₀ _ hq
    apply mem_image.mpr
    refine ⟨i,hi,Prod.ext ?_ ?_⟩
    · dsimp
      rw [hx',←mul_assoc,mul_div_cancel_left₀ _ hx]
    dsimp
    rw [ha',←mul_assoc,mul_div_cancel_left₀ _ ha]
  exact card_image_le.trans (by rw [hc,pentagon_size _ _ s.pos s.coprime hu hn])

end Residue
end HalfFan

end Directions.BandGap.Lift

