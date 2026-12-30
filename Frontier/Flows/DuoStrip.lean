/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoAbsorb

/-!
# Repeated displacements and collinear targets
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo

variable {P : Flow Ω} {ω : Ω} {N R J T H q C : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y u v : ℤ} {X Y I : Finset ℤ} {E : Finset (ℤ × ℤ)} {A : Finset ℝ}


variable {B : ℕ}

theorem Screen.regular (hr : P.Screen ω N R H x y) (hv : P.speed ω x ≠ P.speed ω y) :
    P.Regular ω N R H 0 x y := by
  refine ⟨hv,hr.2,?_⟩
  intro u _ _
  exact ⟨∅,empty_subset _,Nat.zero_le _,by simp⟩

theorem Patch.duo (hp : P.Patch ω Q N H 0 x y) : P.Duo ω Q N H x y := by
  obtain ⟨u,hu,hn,hs,hc,ht,_⟩ := hp
  exact ⟨u,hu,hn,hs,hc,ht⟩

theorem duo_of_triple (hd : P.Travelling ω) (hr : P.Screen ω N R H x y)
    (hv : P.speed ω x ≠ P.speed ω y) (hy : P.ShortTriple ω Q N R y) :
    P.Duo ω Q N H x y := by
  obtain ⟨Y,hY,hy,h₁,h₂⟩ := hy
  obtain ⟨u,hu,hne⟩ := exists_mem_ne (s:=P.satellites ω N R x) (a:=x)
    ((show 1 < 3 by omega).trans_le hr.1)
  obtain ⟨hu,hux,hu'⟩ := mem_filter.mp hu
  refine ⟨u,hu,hne,hux,hd.stays (hux.trans_ne hv)
    (hr.2 hux rfl hu' (by simp)),Or.inr ?_⟩
  refine ⟨Y,hY.trans (filter_subset ..),hy,h₁,h₂,?_⟩
  intro v hv'
  obtain ⟨_,hvy,hv'⟩ := mem_filter.mp (hY hv')
  exact ⟨hvy,hd.stays (hv.trans_eq hvy.symm) (hr.2 rfl hvy (by simp) hv'),
    hd.stays (hux.trans_ne (hv.trans_eq hvy.symm)) (hr.2 hux hvy hu' hv')⟩

def thick (P : Flow Ω) (ω : Ω) (Q : ℤ → ℂ) (N T R H B : ℕ) :=
  (P.exchanges ω N T).filter fun p => P.Screen ω N R H p.1 p.2 ∧
    ¬P.Duo ω Q N H p.1 p.2 ∧ B ≤ (P.crowd ω Q N p).card

theorem RayPlot.thick_bound (hp : P.RayPlot ω J N Q D G) (hd : P.Travelling ω)
    (hf : P.Faithful ω Q N) (hr : 0<R) (T H B : ℕ) :
    (P.thick ω Q N T R H B).card * B ≤
      (Tail.axis N).card^2 * (Tail.axis (N/R+1)).card := by
  rw [sq,←card_product]
  let E := P.thick ω Q N T R H B
  have hv (p) (hp : p ∈ E) : p.1 ∈ Tail.axis N ∧ p.2 ∈ Tail.axis N :=
    mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hh (p) (hp : p ∈ E) : P.Regular ω N R H 0 p.1 p.2 :=
    (mem_filter.mp hp).2.1.regular (mem_filter.mp (mem_filter.mp hp).1).2.1
  refine card_mul_le_card_mul (P.Twin ω Q)
    (fun _ h => (mem_filter.mp h).2.2.2) ?_
  intro r _
  rw [←one_mul (Tail.axis (N/R+1)).card]
  refine Bands.charge (fun p : ℤ × ℤ => p.1/(R:ℤ)) (m:=1)
    (E:=bipartiteBelow (P.Twin ω Q) E r)
    (fun _ h => Bands.bucket hr (hv _ (mem_filter.mp h).1).1) ?_
  intro k _
  by_contra! h
  obtain ⟨⟨x,y⟩,h,⟨u,v⟩,h',hne⟩ := one_lt_card.mp h
  obtain ⟨h,hxk⟩ := mem_filter.mp h
  obtain ⟨h',huk⟩ := mem_filter.mp h'
  obtain ⟨h,he⟩ := mem_filter.mp h
  obtain ⟨h',he'⟩ := mem_filter.mp h'
  exact (mem_filter.mp h).2.2.1 (hp.patch_of_twin hd hf (hv _ h).1 (hv _ h).2
    (hv _ h').1 (hv _ h').2 (hh _ h) (hh _ h')
    (he.shared he') (bucket_close hr (huk.trans hxk.symm)) hne).duo

theorem parallel_crowd {a b : ℝ} {d : ℂ}
    (he : E ⊆ P.exchanges ω N T)
    (hv : ∀ p ∈ E, P.speed ω p.1=a ∧ P.speed ω p.2=b)
    (hn : ∀ p ∈ E, (P.crowd ω Q N p).card < B) (hb : 0 < B) :
    (Rich.parallel (E.image (paired Q)) d).card < B := by
  by_cases hu : (Rich.parallel (E.image (paired Q)) d).Nonempty
  · obtain ⟨c,hc⟩ := hu
    obtain ⟨⟨x,y⟩,hxy,hc'⟩ := mem_image.mp (Rich.mem_parallel.mp hc)
    obtain ⟨h₁,h₂⟩ : Q x=c ∧ Q y=c+d := Prod.mk.inj hc'
    apply lt_of_le_of_lt _ (hn _ hxy)
    apply le_trans _ (show ((P.crowd ω Q N (x,y)).image (fun p => Q p.1)).card ≤
      (P.crowd ω Q N (x,y)).card from card_image_le)
    apply card_le_card
    intro z hz
    obtain ⟨⟨u,v⟩,huv,hz'⟩ := mem_image.mp (Rich.mem_parallel.mp hz)
    obtain ⟨h₃,h₄⟩ : Q u=z ∧ Q v=z+d := Prod.mk.inj hz'
    refine mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨(mem_filter.mp (he huv)).1,
      (hv _ hxy).1.trans (hv _ huv).1.symm,(hv _ hxy).2.trans (hv _ huv).2.symm,?_⟩,h₃⟩
    dsimp only
    rw [h₁,h₂,h₃,h₄,add_sub_cancel_left,add_sub_cancel_left]
  rw [not_nonempty_iff_eq_empty.mp hu,card_empty]
  exact hb

end Flow

end Directions.BandGap.Lift.Rank.Wild
