/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketReady
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Recovering a nearby three-point sample on a long line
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

variable {P : Flow Ω} {ω : Ω} {N R M T L J l B : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y z u t : ℤ} {a b : ℂ}

variable (P)

def ShortTriple (ω : Ω) (Q : ℤ → ℂ) (N R : ℕ) (x : ℤ) : Prop :=
  ∃ X ⊆ P.satellites ω N R x, x ∈ X ∧ 3 ≤ X.card ∧ Collinear ℝ (↑(X.image Q) : Set ℂ)

def missed (ω : Ω) (Q : ℤ → ℂ) (N R B : ℕ) : Finset ℤ :=
  (Tail.axis N).filter fun i => P.LongLine ω Q N B i ∧ ¬P.ShortTriple ω Q N R i

def respects (ω : Ω) (Q : ℤ → ℂ) (N : ℕ) (x : ℤ) (e : ℂ × ℂ) : Prop :=
  e.1 ∈ (P.peers ω x N).image Q ∧ e.1 ≠ e.2 ∧ Collinear ℝ ({e.1,e.2,Q x} : Set ℂ)

variable {P}

theorem long_respects (h : P.LongLine ω Q N B x) :
    B^2 ≤ (bipartiteAbove (P.respects ω Q N)
      (((Tail.axis N).image Q) ×ˢ ((Tail.axis N).image Q)) x).card := by
  obtain ⟨X,hX,hx,hc,hh⟩ := h
  have hf : B^2 ≤ X.offDiag.card := by
    rw [offDiag_card,←Nat.mul_sub_one,sq]
    exact Nat.mul_le_mul hh.le (by omega)
  apply hf.trans
  apply card_le_card
  intro e he
  obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp he
  have hi : X ⊆ (Tail.axis N).image Q := hX.trans (image_mono Q (filter_subset ..))
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hi ha,hi hb⟩,hX ha,hn,hc.subset ?_⟩
  intro z hz
  rcases hz with rfl|rfl|rfl <;> assumption

theorem RayPlot.common_peer (hp : P.RayPlot ω J N Q D G)
    (h : a ∈ (P.peers ω x N).image Q) (h' : a ∈ (P.peers ω y N).image Q) :
    P.speed ω x = P.speed ω y := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨v,hv,h⟩ := mem_image.mp h'
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  rw [hp.injective hv hu h] at hv'
  exact hu'.symm.trans hv'

theorem respects_line (h : P.respects ω Q N x (a,b)) :
    Q x ∈ affineSpan ℝ ({a,b} : Set ℂ) :=
  h.2.2.mem_affineSpan_of_mem_of_ne (Set.mem_insert ..)
    (Set.mem_insert_of_mem _ (Set.mem_insert ..)) (by simp) h.2.1

theorem RayPlot.few_misses (hp : P.RayPlot ω J N Q D G) (hr : 0<R) (B : ℕ) (a b : ℂ) :
    (bipartiteBelow (P.respects ω Q N) (P.missed ω Q N R B) (a,b)).card ≤
      2*(Tail.axis (N/R+1)).card := by
  refine Bands.charge (fun x => x/(R:ℤ)) (E:=bipartiteBelow (P.respects ω Q N)
    (P.missed ω Q N R B) (a,b)) (m:=2)
    (fun _ h => Bands.bucket hr (mem_filter.mp (mem_filter.mp h).1).1) ?_
  intro k hk
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
  obtain ⟨hx,hxk⟩ := mem_filter.mp hx
  obtain ⟨hy,hyk⟩ := mem_filter.mp hy
  obtain ⟨hz,hzk⟩ := mem_filter.mp hz
  obtain ⟨hx,hxa⟩ := mem_filter.mp hx
  obtain ⟨hy,hya⟩ := mem_filter.mp hy
  obtain ⟨hz,hza⟩ := mem_filter.mp hz
  obtain ⟨hx,_,hn⟩ := mem_filter.mp hx
  have hx' : x ∈ P.satellites ω N R x := mem_filter.mpr ⟨hx,rfl,by simp⟩
  have hy' : y ∈ P.satellites ω N R x :=
    mem_filter.mpr ⟨(mem_filter.mp hy).1,hp.common_peer hya.1 hxa.1,
      bucket_close hr (hyk.trans hxk.symm)⟩
  have hz' : z ∈ P.satellites ω N R x :=
    mem_filter.mpr ⟨(mem_filter.mp hz).1,hp.common_peer hza.1 hxa.1,
      bucket_close hr (hzk.trans hxk.symm)⟩
  apply hn
  refine ⟨{x,y,z},insert_subset hx' (insert_subset hy' (singleton_subset_iff.mpr hz')),
    mem_insert_self ..,by simp [hxy,hxz,hyz],?_⟩
  simpa only [image_insert,image_singleton,coe_insert,coe_singleton] using
    collinear_triple_of_mem_affineSpan_pair (respects_line hxa) (respects_line hya)
      (respects_line hza)

theorem RayPlot.misses_bound (hp : P.RayPlot ω J N Q D G) (hr : 0<R) (B : ℕ) :
    (P.missed ω Q N R B).card * B^2 ≤
      (Tail.axis N).card^2 * (2*(Tail.axis (N/R+1)).card) := by
  have h := card_mul_le_card_mul (P.respects ω Q N)
    (s:=P.missed ω Q N R B) (fun _ hx => long_respects (mem_filter.mp hx).2.1)
    (fun p _ => hp.few_misses hr B p.1 p.2)
  apply h.trans
  rw [card_product,sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul card_image_le card_image_le)

end Flow

end Directions.BandGap.Lift.Rank.Wild
