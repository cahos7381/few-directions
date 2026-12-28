module

public import Directions.NearMinimum.SpreadReadings

/-!
# Dual point-line representations for arbitrarily placed ordered triangles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
namespace Chart

variable (a : Chart P I)

theorem make_table (hu : a.Clean U) (hn : ∀ i ∈ I, (U i).card ≤ n)
    (hq : 1 ≤ q) (hc : a.Thin U q) :
    ∃ b : Table I (a.row U) n q, b.view = a.view := by
  have ht : Set.InjOn (fun i => (a.frame i).t) ↑I := a.inj
  let M := I.offDiag.image fun t => line (a.frame t.1) (a.frame t.2)
  obtain ⟨w,hw⟩ := finite_tilt M
  let J := I.offDiag.image fun t => join w (a.frame t.1) (a.frame t.2)
  let change := fun l : ℂ => Function.invFunOn (tilt w) ↑M l.re
  have hch (i j) (hm : (i,j) ∈ I.offDiag) :
      change (join w (a.frame i) (a.frame j)) = line (a.frame i) (a.frame j) :=
    hw.leftInvOn_invFunOn (show line (a.frame i) (a.frame j) ∈ M from
      mem_image.mpr ⟨(i,j),hm,rfl⟩)
  have he (l : ℂ) (hl : l ∈ J) : tilt w (change l) = l.re := by
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp hl
    rw [hch i j hm]
    rfl
  refine ⟨⟨fun i => shadow w (a.frame i),?_,J,a.view,
    fun i h => a.view_inj hu h,change,?_,?_,?_,?_,
    fun i h => a.cap hu hq hc h⟩,rfl⟩
  · intro i hm j hn he
    exact ht hm hn (congrArg Complex.re he)
  · intro i _ l hl m hm hd
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    obtain ⟨hm,hm'⟩ := mem_filter.mp hm
    exact ST.slope_ext hl' hm' (by rw [←he l hl,←he m hm,hd])
  · intro i hm j hn hd
    have ha : (i,j) ∈ I.offDiag := mem_offDiag.mpr ⟨hm,hn,hd⟩
    have hh : (a.frame i).t ≠ (a.frame j).t := fun e => hd (ht hm hn e)
    refine ⟨_,mem_image.mpr ⟨(i,j),ha,rfl⟩,first ..,second _ _ _ hh,?_⟩
    intro t h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h
    rw [hch i j ha]
    obtain ⟨he,hr⟩ := a.equivalent hu hm h₁
    exact incidence he (a.equivalent hu hn h₂).1 hh hr
  · intro l hl
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp hl
    obtain ⟨hm,hn,hd⟩ := mem_offDiag.mp hm
    exact ⟨i,hm,j,hn,hd,first ..,second _ _ _ (fun e => hd (ht hm hn e))⟩
  intro i hm
  rw [a.row_size hu hm]
  exact hn _ hm

theorem palette (hs : ∀ i ∈ I, U i ⊆ V i) :
    (I.biUnion (a.row U)).card ≤ (a.spectrum V).card := by
  apply le_trans _ (card_image_le (f := encode (slopeSet P)))
  apply card_le_card
  intro t ht
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨(a.d i).slopes p,
    mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (hs i hi hp)⟩,rfl⟩

end Chart

end Spread

end Views

end Directions
