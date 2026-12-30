module

public import Addenda.Angles.AngleRayMediant

/-!
# Either one small rational point or two explicitly bounded points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleRay

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}
open AngleGrid

variable {a : ι} {f g h : ι → ℝ} {z v : ι → ℤ} {M N : ℕ}

def mobile (a : ι) (f : ι → ℝ) :=
  ∃ g,normalized a g ∧ comparisons f g ∧ g≠f

def doubleGrid (a : ι) (f : ι → ℝ) (B C : ℕ) :=
  ∃ M≤B,∃ N≤C,∃ z v, onGrid a f M z ∧ onGrid a f N v ∧ fractions M z≠fractions N v

theorem mobile.alt (h : mobile a f) (hf : normalized a f) (g : ι → ℝ) :
    ∃ h,normalized a h ∧ comparisons f h ∧ h≠g := by
  by_cases he : f=g
  · rwa [←he]
  exact ⟨f,hf,fun _ _ _ _ _ _ => Iff.rfl,he⟩

theorem doubleGrid.moves {B C : ℕ} (h : doubleGrid a f B C) (hf : normalized a f) :
    mobile a f := by
  obtain ⟨M,_,N,_,z,v,hz,hv,hn⟩ := h
  by_cases he : fractions M z=f
  · exact ⟨_,hv.normal hf,hv.2.2,he ▸ hn.symm⟩
  exact ⟨_,hz.normal hf,hz.2.2,he⟩

theorem mobile.second [Fintype ι] (h : mobile a f) (hf : normalized a f)
    (hz : onGrid a f M z) :
    ∃ N≤tinyCost (Fintype.card ι),∃ v,onGrid a f (M+N) (z+v) ∧
      fractions (M+N) (z+v)≠fractions M z := by
  obtain ⟨g,hg,hh,he⟩ := h.alt hf (fractions M z)
  obtain ⟨N,hb,v,hv,hd⟩ := different hg hz.1 hz.2.1 he
  have hw : weakGrid a f N v := ⟨hv.1,hv.2.1,relax.join hh hv.2.2⟩
  exact ⟨N,hb,v,hz.combine hw,mediant_ne hz.1 hv.1 hd⟩

theorem mobile_iff [Fintype ι] (hf : normalized a f) :
    mobile a f ↔ doubleGrid a f (ceilingSize (Fintype.card ι)) (secondCost (Fintype.card ι)) := by
  refine ⟨?_,fun h => h.moves hf⟩
  intro h
  obtain ⟨M,hM,hb,z,hz,hc⟩ := transfer_index a f
  have hg : onGrid a f M z := ⟨hM,hz,hc⟩
  obtain ⟨N,hN,v,hv,hd⟩ := h.second hf hg
  exact ⟨M,hb,M+N,Nat.add_le_add hb hN,z,_,hg,hv,hd.symm⟩

theorem fixed [Fintype ι] (hf : normalized a f) (hh : ¬mobile a f) :
    ∃ N : ℕ,0<N ∧ N≤tinyCost (Fintype.card ι) ∧ ∃ v,f=fractions N v := by
  obtain ⟨M,hM,_,z,hz,hc⟩ := transfer_index a f
  have hg : onGrid a f M z := ⟨hM,hz,hc⟩
  have he : f=fractions M z := by_contra fun h => hh ⟨_,hg.normal hf,hc,Ne.symm h⟩
  obtain ⟨N,hb,v,hv⟩ := small hf
  refine ⟨N,hv.1,hb,v,?_⟩
  by_contra h
  have hd : fractions N v≠fractions M z := he ▸ Ne.symm h
  have hu := hg.combine hv
  exact hh ⟨_,hu.normal hf,hu.2.2,(mediant_ne hM hv.1 hd).trans_eq he.symm⟩

end AngleRay

end Directions
