/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoAmbient

/-!
# Two close companions of a repeated velocity produce a three-ray record
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo Views.Spread Observers

variable {P : Flow Ω} {ω : Ω} {N R M T L J l B C H K : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y z u v t : ℤ} {X Y : Finset ℤ} {E : Finset (ℤ × ℤ)}

theorem trio {W : Finset ℤ} (h : 3 ≤ W.card) (x : ℤ) :
    ∃ u ∈ W, ∃ v ∈ W, x ≠ u ∧ x ≠ v ∧ u ≠ v := by
  have hh : 1 < (W.erase x).card := by
    by_cases hx : x ∈ W
    · have := card_erase_add_one hx
      omega
    rw [erase_eq_of_notMem hx]
    omega
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hh
  exact ⟨u,(mem_erase.mp hu).2,v,(mem_erase.mp hv).2,(mem_erase.mp hu).1.symm,
    (mem_erase.mp hv).1.symm,hn⟩

variable (P)

def Screen (ω : Ω) (N R H : ℕ) (x y : ℤ) : Prop :=
  3 ≤ (P.satellites ω N R x).card ∧ Quick (P.speed ω) (P.contact ω) R H x y

def glitches (ω : Ω) (N T R H : ℕ) :=
  (P.exchanges ω N T).filter fun p => ¬P.Screen ω N R H p.1 p.2

def LocalRow (ω : Ω) (N R : ℕ) (u v : ℤ → ℤ) : Prop :=
  ∀ x, 3 ≤ (P.satellites ω N R x).card →
    u x ∈ P.satellites ω N R x ∧ v x ∈ P.satellites ω N R x ∧
      x ≠ u x ∧ x ≠ v x ∧ u x ≠ v x

theorem rows (ω : Ω) (N R : ℕ) : ∃ u v, P.LocalRow ω N R u v := by
  have hh (x) (h : 3 ≤ (P.satellites ω N R x).card) :
      ∃ u v, u ∈ P.satellites ω N R x ∧ v ∈ P.satellites ω N R x ∧
        x ≠ u ∧ x ≠ v ∧ u ≠ v := by
    obtain ⟨u,hu,v,hv,he⟩ := trio h x
    exact ⟨u,v,hu,hv,he⟩
  choose! u v h using hh
  exact ⟨u,v,h⟩

variable {P}

def branch (Q : ℤ → ℂ) (N : ℕ) (u : ℤ → ℤ) (x : ℂ) :=
  Q (u (invFunOn Q (Tail.axis N) x))

theorem RayPlot.branch_at (h : P.RayPlot ω J N Q D G) (u : ℤ → ℤ) (hx : x ∈ Tail.axis N) :
    branch Q N u (Q x) = Q (u x) := by
  rw [Flow.branch,h.injective.leftInvOn_invFunOn hx]

theorem RayPlot.pair_inj (h : P.RayPlot ω J N Q D G)
    (hs : E ⊆ P.exchanges ω N T) : Set.InjOn (paired Q) ↑E := by
  intro a ha b hb h'
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp (hs ha)).1
  obtain ⟨h₃,h₄⟩ := mem_product.mp (mem_filter.mp (hs hb)).1
  exact Prod.ext (h.injective h₁ h₃ (congrArg Prod.fst h'))
    (h.injective h₂ h₄ (congrArg Prod.snd h'))

theorem paired_subset (hs : E ⊆ X ×ˢ Y) :
    E.image (paired Q) ⊆ X.image Q ×ˢ Y.image Q := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨h₁,h₂⟩ := mem_product.mp (hs hp)
  exact mem_product.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩

variable {u₁ u₂ : ℤ → ℤ}

theorem RayPlot.record (h : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hs : E ⊆ P.exchanges ω N T) (hr : P.LocalRow ω N R u₁ u₂)
    (hf : ∀ p ∈ E, P.Screen ω N R H p.1 p.2) :
    Sample (E.image (paired Q)) (branch Q N u₁) (branch Q N u₂) := by
  have hh {x y : ℤ} (hxy : (x,y) ∈ E) :
      Q x ≠ Q (u₁ x) ∧ Q x ≠ Q (u₂ x) ∧ Q (u₁ x) ≠ Q (u₂ x) ∧
      Directions.turn (Q x) (Q (u₁ x)) (Q y) ≠ 0 ∧
      Q y ∉ (triple (branch Q N u₁) (branch Q N u₂) (Q x)).pts := by
    obtain ⟨hm,hv,_⟩ := mem_filter.mp (hs hxy)
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hr x (hf _ hxy).1
    obtain ⟨hu,hu',_⟩ := mem_filter.mp h₁
    obtain ⟨hw,hw',_⟩ := mem_filter.mp h₂
    dsimp only at hx hy hv
    have hne := h.injective.ne hx hu h₃
    have hn := h.injective.ne hx hy (ne_of_apply_ne _ hv)
    refine ⟨hne,h.injective.ne hx hw h₄,h.injective.ne hu hw h₅,
      fun ht => h.hidden he hx hu hy hv hu'.symm h₃ ((collinear_iff_turn hne hn).mpr ht),?_⟩
    simp only [Tri.pts,triple,h.branch_at u₁ hx,h.branch_at u₂ hx,mem_insert,mem_singleton]
    exact fun hg => hg.elim hn.symm (fun hg => hg.elim
      (h.injective.ne hy hu (ne_of_apply_ne _ (hv.symm.trans_eq hu'.symm)))
      (h.injective.ne hy hw (ne_of_apply_ne _ (hv.symm.trans_eq hw'.symm))))
  have hmem {a b : ℂ} (h : (a,b) ∈ E.image (paired Q)) :
      ∃ x y, (x,y) ∈ E ∧ a=Q x ∧ b=Q y := by
    obtain ⟨⟨x,y⟩,h₀,he'⟩ := mem_image.mp h
    exact ⟨x,y,h₀,(Prod.mk.inj he'.symm)⟩
  constructor
  · intro a b ha
    obtain ⟨x,y,hxy,rfl,rfl⟩ := hmem ha
    have hx := (mem_product.mp (mem_filter.mp (hs hxy)).1).1
    rw [h.branch_at u₁ hx,h.branch_at u₂ hx]
    exact ⟨(hh hxy).1,(hh hxy).2.1,(hh hxy).2.2.1⟩
  · intro a b ha
    obtain ⟨x,y,hxy,rfl,rfl⟩ := hmem ha
    rw [h.branch_at u₁ (mem_product.mp (mem_filter.mp (hs hxy)).1).1]
    exact (hh hxy).2.2.2.1
  intro a b ha
  obtain ⟨x,y,hxy,rfl,rfl⟩ := hmem ha
  exact (hh hxy).2.2.2.2

end Flow

end Directions.BandGap.Lift.Rank.Wild
