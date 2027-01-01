/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoRead

/-!
# Uniform same-side and opposite-side contacts
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D N A b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Shelves

structure Nearby (P : Finset ℂ) (i : ℕ) (r : ℤ) (N : ℕ) (e : ℂ × ℂ) : Prop where
  edge : e ∈ P.offDiag
  left : place P i e.1-r ∈ Tail.axis N
  right : place P i e.2-r ∈ Tail.axis N
  time : delta i (tick P e.1 e.2) ≤ N

theorem Nearby.swap (h : Nearby P i r N e) : Nearby P i r N e.swap := by
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp h.edge
  refine ⟨mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,h.right,h.left,?_⟩
  rw [Prod.fst_swap,Prod.snd_swap,tick_symm]
  exact h.time

def Aligned (e f : ℂ × ℂ) : Prop := e.1.re < e.2.re ↔ f.1.re < f.2.re

structure Palette (P : Finset ℂ) (i : ℕ) (r : ℤ) (N A b : ℕ) : Prop where
  same : ∀ ⦃e f⦄, Nearby P i r N e → Nearby P i r N f → Aligned e f → e.1 ≠ f.1 →
    b+N < delta i (tick P e.1 f.1)
  mixed : ∀ ⦃e f⦄, Nearby P i r N e → Nearby P i r N f → Aligned e f →
    delta i (tick P e.1 f.2) ≤ A
  order : ∀ ⦃e f g⦄, Nearby P i r N e → Nearby P i r N f → Nearby P i r N g →
    Aligned e g → Aligned f g → tick P e.1 g.2 < tick P f.1 g.2 →
    if g.1.re < g.2.re then place P i f.1 < place P i e.1 else place P i e.1 < place P i f.1

def Recorded (P : Finset ℂ) (i : ℕ) (r : ℤ) (N q H : ℕ) :=
  ∀ F : Finset (ℂ × ℂ), (∀ e ∈ F, Nearby P i r N e) →
    ∃ U ⊆ F, q*(F.card-U.card) < N^2 ∧ Dictionary U H N

end Directions.BandGap.Lift.TwoObserver



namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
open Projection (spot)


open Shelves
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {D L k C j : ℕ}

open TwoObserver

variable {A b N i : ℕ} {z r a d a' d' : ℤ} {Q : ℤ → ℂ} {U : Finset ℂ}
  {e f g : ℂ × ℂ}

theorem aligned_two (hn : ¬(system B).Three x)
    (he : (system B).speed x a ≠ (system B).speed x d)
    (hf : (system B).speed x a' ≠ (system B).speed x d')
    (hs : (system B).speed x d < (system B).speed x a ↔
      (system B).speed x d' < (system B).speed x a') :
    (system B).speed x a = (system B).speed x a' ∧
      (system B).speed x d = (system B).speed x d' := by
  let v := (system B).speed x
  have h (j) : v a = v j ∨ v d = v j := by
    by_contra! h
    exact hn ⟨a,d,j,he,h.1,h.2⟩
  rcases h a' with ha|ha <;> rcases h d' with hd|hd
  · exact (hf (ha.symm.trans hd)).elim
  · exact ⟨ha,hd⟩
  · change v d < v a ↔ v d' < v a' at hs
    rw [←ha,←hd] at hs
    rcases he.lt_or_gt with h|h
    · exact (h.not_gt (hs.mpr h)).elim
    exact (h.not_gt (hs.mp h)).elim
  exact (hf (ha.symm.trans hd)).elim

theorem Atlas.indexed (ha : Atlas x U i r N A b Q) (hu : Projection.Clean U)
    (h : Nearby U i r N e) :
    ∃ a ∈ Tail.axis N, ∃ d ∈ Tail.axis N, e = (Q a,Q d) ∧
       (system B).speed x a ≠ (system B).speed x d ∧
       (system B).contact x a d ∈ Tail.axis N ∧
       (e.1.re < e.2.re ↔ (system B).speed x d < (system B).speed x a) := by
  let a := place U i e.1-r
  let d := place U i e.2-r
  obtain ⟨hu₁,hu₂,hn⟩ := mem_offDiag.mp h.edge
  obtain ⟨ha₁,ha₂⟩ := ha.read a h.left
  obtain ⟨hd₁,hd₂⟩ := ha.read d h.right
  have ha' : Q a=e.1 := SpanCount.order_inj hu i ha₁ hu₁ (ha₂.trans (sub_add_cancel _ _))
  have hd' : Q d=e.2 := SpanCount.order_inj hu i hd₁ hu₂ (hd₂.trans (sub_add_cancel _ _))
  have hne : a ≠ d := ne_of_apply_ne Q (ha'.trans_ne (hn.trans_eq hd'.symm))
  have ht := h.time
  rw [← ha',← hd'] at ht
  have hv : (system B).speed x a ≠ (system B).speed x d := fun h' =>
    (ha.far a h.left d h.right hne h').not_ge (ht.trans (Nat.le_add_left _ b))
  obtain ⟨hee,_,hl⟩ := ha.mixed a h.left d h.right hv
  refine ⟨a,h.left,d,h.right,Prod.ext ha'.symm hd'.symm,hv,mem_Icc.mpr ?_,?_⟩
  · unfold delta at ht
    omega
  rw [←ha',←hd']
  exact hl

theorem Atlas.exchanges (ha : Atlas x U i r N A b Q) (hu : Projection.Clean U)
    (h : Nearby U i r N e) :
    e ∈ ((system B).exchanges x N N).image (Flow.paired Q) := by
  obtain ⟨a,ha,d,hd,rfl,hv,ht,_⟩ := ha.indexed hu h
  exact mem_image.mpr ⟨(a,d),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hd⟩,hv,ht⟩,rfl⟩

theorem Atlas.palette (ha : Atlas x U i r N A b Q) (hu : Projection.Clean U)
    (hc : Core z x) : Palette U i r N A b := by
  constructor
  · intro e f he hf hs hn
    obtain ⟨a,ha',d,hd,rfl,hv,_,hl⟩ := ha.indexed hu he
    obtain ⟨a',ha'',d',hd',rfl,hv',_,hl'⟩ := ha.indexed hu hf
    have hh := aligned_two hc.starts.1 hv hv' (hl.symm.trans (Iff.trans hs hl'))
    exact ha.far _ ha' _ ha'' (ne_of_apply_ne Q hn) hh.1
  · intro e f he hf hs
    obtain ⟨a,ha',d,hd,rfl,hv,_,hl⟩ := ha.indexed hu he
    obtain ⟨a',ha'',d',hd',rfl,hv',_,hl'⟩ := ha.indexed hu hf
    have hh := aligned_two hc.starts.1 hv hv' (hl.symm.trans (Iff.trans hs hl'))
    exact (ha.mixed _ ha' _ hd' (hv.trans_eq hh.2)).2.1
  intro e f g he hf hg hs hs' ht
  obtain ⟨a,ha',d,hd,rfl,hv,_,hl⟩ := ha.indexed hu he
  obtain ⟨a',ha'',d',hd',rfl,hv',_,hl'⟩ := ha.indexed hu hf
  obtain ⟨c,hc',u,hu',rfl,hw,_,hw'⟩ := ha.indexed hu hg
  have h₁ := (aligned_two hc.starts.1 hv hw (hl.symm.trans (Iff.trans hs hw'))).1
  have h₂ := (aligned_two hc.starts.1 hv' hw (hl'.symm.trans (Iff.trans hs' hw'))).1
  have h₃ := (ha.mixed _ ha' _ hu' (h₁.trans_ne hw)).1
  have h₄ := (ha.mixed _ ha'' _ hu' (h₂.trans_ne hw)).1
  have h₅ : (system B).contact x a u < (system B).contact x a' u := by
    rw [←h₃,←h₄]
    exact sub_lt_sub_right (Int.ofNat_lt.mpr ht) _
  simp only [(ha.read a ha').2,(ha.read a' ha'').2,add_lt_add_iff_right]
  split
  · rename_i h
    have h' := (hw'.mp h).trans_eq h₁.symm
    exact lt_of_not_ge fun h'' => h₅.not_ge
      (hc.typical.moves.contacts_anti hc.single hc.typical.separates (h₁.trans h₂.symm) h'' h')
  rename_i h
  have h' := h₂.trans_lt (lt_of_le_of_ne (not_lt.mp (mt hw'.mpr h)) hw)
  exact lt_of_not_ge fun h'' => h₅.not_ge
    (hc.typical.moves.contacts_mono hc.single hc.typical.separates (h₂.trans h₁.symm) h'' h')

end Drawing

end Directions.BandGap.Lift.Rank.Wild
