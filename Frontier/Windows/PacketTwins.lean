/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketPencils

/-!
# Common-displacement pairs that fail to give a local parallelogram
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands

variable {P : Flow Ω} {ω : Ω} {N R M T L J l B C H K : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y z u v t : ℤ} {a b : ℂ}

variable (P)

def Faithful (ω : Ω) (Q : ℤ → ℂ) (N : ℕ) : Prop :=
  ∀ ⦃x y u v⦄, x ∈ Tail.axis N → y ∈ Tail.axis N → u ∈ Tail.axis N → v ∈ Tail.axis N →
    P.speed ω x ≠ P.speed ω y → P.speed ω u ≠ P.speed ω v →
    Q y-Q x = Q v-Q u → P.contact ω x y = P.contact ω u v

def Twin (ω : Ω) (Q : ℤ → ℂ) (p q : ℤ × ℤ) : Prop :=
  P.speed ω p.1 = P.speed ω q.1 ∧ P.speed ω p.2 = P.speed ω q.2 ∧
    Q p.2-Q p.1 = Q q.2-Q q.1

def crowd (ω : Ω) (Q : ℤ → ℂ) (N : ℕ) (p : ℤ × ℤ) :=
  bipartiteAbove (P.Twin ω Q) (Tail.axis N ×ˢ Tail.axis N) p

def untwinned (ω : Ω) (Q : ℤ → ℂ) (L N T R M l B : ℕ) :=
  (P.events ω L N T).filter fun p => P.Regular ω N R M l p.1 p.2 ∧
    ¬P.Patch ω Q N M l p.1 p.2 ∧ B ≤ (P.crowd ω Q N p).card

variable {P}

theorem Twin.shared {p q r : ℤ × ℤ} (h : P.Twin ω Q p r) (h' : P.Twin ω Q q r) :
    P.Twin ω Q p q :=
  ⟨h.1.trans h'.1.symm,h.2.1.trans h'.2.1.symm,h.2.2.trans h'.2.2.symm⟩

theorem RayPlot.patch_of_twin (hp : P.RayPlot ω J N Q D G) (hd : P.Travelling ω)
    (hf : P.Faithful ω Q N)
    (hx : x ∈ Tail.axis N) (hy : y ∈ Tail.axis N) (hu : u ∈ Tail.axis N) (hv : v ∈ Tail.axis N)
    (hr : P.Regular ω N R M l x y) (hr' : P.Regular ω N R M l u v)
    (he : P.Twin ω Q (x,y) (u,v)) (hux : (u-x).natAbs ≤ R) (hn : (x,y) ≠ (u,v)) :
    P.Patch ω Q N M l x y := by
  obtain ⟨h₁,h₂,h₃⟩ := he
  dsimp only at h₁ h₂ h₃
  have ht := hf hx hy hu hv hr.1 hr'.1 h₃
  have hne : u ≠ x := by
    intro h
    subst u
    exact hn (Prod.ext rfl (hp.injective hy hv (sub_left_inj.mp h₃)))
  have hne' : v ≠ y := by
    intro h
    subst v
    exact hne (hp.injective hu hx (sub_right_inj.mp h₃).symm)
  refine ⟨u,hu,hne,h₁.symm,hd.stays (h₁.symm.trans_ne hr.1)
    (hr.2.1 h₁.symm rfl hux (by simp)),Or.inl ?_,hr.2.2 h₁.symm hux⟩
  rw [ht]
  exact ⟨v,hv,hne',h₂.symm,h₃.symm,hd.stays (h₁.trans_ne hr'.1)
    (hr'.2.1 h₁ rfl (by omega) (by simp)),hd.stays hr'.1 (by simp)⟩

theorem RayPlot.twins_bound (hp : P.RayPlot ω J N Q D G) (hd : P.Travelling ω)
    (hf : P.Faithful ω Q N) (hr : 0<R) (L T M l B : ℕ) :
    (P.untwinned ω Q L N T R M l B).card * B ≤
      (Tail.axis N).card^2 * (Tail.axis (N/R+1)).card := by
  rw [sq,←card_product]
  let E := P.untwinned ω Q L N T R M l B
  have hv (p) (hp : p ∈ E) : p.1 ∈ Tail.axis N ∧ p.2 ∈ Tail.axis N :=
    mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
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
    (hv _ h').1 (hv _ h').2 (mem_filter.mp h).2.1 (mem_filter.mp h').2.1
    (he.shared he') (bucket_close hr (huk.trans hxk.symm)) hne)

theorem coupled_crowd (h : Rich.Coupled
    (P.observedClass ω Q L N T (P.speed ω x) (P.speed ω y)) H K T C (Q x) (Q y))
    (hb : C*B < T) : B ≤ (P.crowd ω Q N (x,y)).card := by
  obtain ⟨d,_,_,hc⟩ := h
  have h' := (Nat.lt_of_mul_lt_mul_left (hb.trans_le hc)).le
  apply h'.trans
  apply (card_le_card (filter_subset ..)).trans
  apply le_trans _ (show ((P.crowd ω Q N (x,y)).image (fun p => Q p.1)).card ≤
    (P.crowd ω Q N (x,y)).card from card_image_le)
  apply card_le_card
  intro a ha
  obtain ⟨⟨u,v⟩,hh,hh'⟩ := mem_image.mp (Rich.mem_parallel.mp ha)
  obtain ⟨hh,hu,hv⟩ := mem_filter.mp hh
  obtain ⟨ha,hv'⟩ : Q u=a ∧ Q v=a+(Q y-Q x) := Prod.mk.inj hh'
  refine mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨(mem_filter.mp hh).1,
    hu.symm,hv.symm,?_⟩,ha⟩
  dsimp only
  rw [ha,hv',add_sub_cancel_left]

end Flow

end Directions.BandGap.Lift.Rank.Wild
