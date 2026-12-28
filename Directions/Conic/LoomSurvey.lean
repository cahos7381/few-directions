module

public import Directions.Conic.LoomTint

/-!
Fixed-block projection marks. The scan below specializes the project's
WireSurvey → WireSpan → WireWeight → WireCheap → WireNarrow → WireTraffic
→ WireNearby → WireSplit → WireMarked argument to nonconsecutive endpoint
pairs. The only changes of substance are the input selection, disjointness,
repetition and endpoint-hit statements. The common sweep constants stay fixed.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions.Wiring.Sectors
namespace Tint

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation
variable {U : Finset (Finset ℂ)} {f : Branch} {b₁ : Bool}
  {e₁ e₂ e₃ : ℂ × ℂ} {R T L κ : ℕ}

abbrev Bar := Sigma fun _ : Finset ℂ => ℂ × ℂ

def bars (P : Finset ℂ) (U : Finset (Finset ℂ)) (κ : ℕ) := U.sigma fun X => picked P X κ

structure Survey (P : Finset ℂ) (U : Finset (Finset ℂ)) (κ : ℕ) where
  reg : Regular P
  G : Board P
  full : ∀ X∈U, Full P X

variable {v₀ v₁ : Bar} {D : Finset Bar}

theorem part_bar (hv : v₀∈bars P U κ) :
    v₀.1∈U ∧ v₀.2∈picked P v₀.1 κ := mem_sigma.mp hv

namespace Survey
variable (σ : Survey P U κ)

def src (v : Bar) := σ.G.col v.2.1
def dst (v : Bar) := σ.G.col v.2.2

def table : Frame U :=
  ⟨fun _ => 1,fun X i => (railOf P X κ).height (σ.G.read i).re,
    fun i => Real.exp (σ.G.read i).im⟩

theorem mass : σ.table.mass=U.card := by simp [Frame.mass,table]

theorem stable : σ.table.Stable P.card 78 :=
  fun _ _ _ _ => Branch.stable _ _ σ.G.nd _

include σ

omit σ in
theorem bars_large (h : ∀ X∈U,R≤(picked P X κ).card) : U.card*R ≤ 4*(bars P U κ).card := by
  rw [bars,card_sigma,mul_sum,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun X hx => (h X hx).trans (Nat.le_mul_of_pos_left _ (show 0 < 4 by decide))

theorem member (hv : v₀∈bars P U κ) : v₀.2.1∈P ∧ v₀.2.2∈P := by
  obtain ⟨hx,hh⟩ := part_bar hv
  obtain ⟨ha,hb,_⟩ := from_picked hh
  exact ⟨(σ.full _ hx).sub ha,(σ.full _ hx).sub hb⟩

theorem columns (hv : v₀∈bars P U κ) : σ.src v₀ < σ.dst v₀ ∧ σ.dst v₀<P.card :=
  ⟨σ.G.less (σ.member hv).1 (σ.member hv).2 (from_picked (part_bar hv).2).2.2.1,
    σ.G.bound _ (σ.member hv).2⟩

theorem both (hv : v₀∈bars P U κ) : σ.table.h v₀.1 (σ.src v₀)=σ.table.y (σ.src v₀) ∧
    σ.table.h v₀.1 (σ.dst v₀)=σ.table.y (σ.dst v₀) := by
  have he := (from_picked (part_bar hv).2).2.2.2
  simp only [table,src,dst,σ.G.right _ (σ.member hv).1,σ.G.right _ (σ.member hv).2]
  exact he

omit σ in
theorem one_origin (_hx : X∈U) (he : e₁∈picked P X κ) (hf : e₂∈picked P X κ)
    (h : e₁.1=e₂.1) : e₁=e₂ := picked_origin he hf h

theorem follow (hx : X∈U) (he : e₁∈picked P X κ) (hf : e₂∈picked P X κ)
    (h : σ.G.col e₁.1<σ.G.col e₂.1) : σ.G.col e₁.2≤σ.G.col e₂.1 := by
  have hs := (σ.full _ hx).sub
  obtain ⟨ha,hb,_,hc⟩ := from_picked he
  obtain ⟨hd,_,_,hg⟩ := from_picked hf
  have h₁ : e₁.1.re<e₂.1.re := by
    rcases lt_trichotomy e₁.1.re e₂.1.re with hl|hl|hl
    · exact hl
    · exact (h.ne (congrArg _ (σ.reg.sep (hs ha) (hs hd) hl))).elim
    exact (h.not_gt (σ.G.less (hs hd) (hs ha) hl)).elim
  have hh := picked_follow he hf h₁
  rcases hh.eq_or_lt with hl|hl
  · exact (congrArg _ (σ.reg.sep (hs hb) (hs hd) hl)).le
  exact (σ.G.less (hs hb) (hs hd) hl).le

end Survey

namespace Survey
variable (σ : Survey P U κ)

def interval (e : ℂ × ℂ) := Ico (σ.G.col e.1) (σ.G.col e.2)

theorem disjoint (hx : X∈U) :
    (↑(picked P X κ) : Set (ℂ × ℂ)).PairwiseDisjoint σ.interval := by
  intro e he f hf hne
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  obtain ⟨hl',hr'⟩ := mem_Ico.mp hi'
  rcases lt_trichotomy (σ.G.col e.1) (σ.G.col f.1) with hh|hh|hh
  · have := σ.follow hx he hf hh
    omega
  · have hs := (σ.full _ hx).sub
    exact hne (one_origin hx he hf (σ.G.inj (hs (from_picked he).1) (hs (from_picked hf).1) hh))
  have := σ.follow hx hf he hh
  omega

def motion (f : ℕ → ℕ) (e : ℂ × ℂ) :=
  ∑ j∈σ.interval e,Sweep.gap (f j) (f (j+1))

theorem motion_le (hx : X∈U) (f : ℕ → ℕ) :
    (∑ e∈picked P X κ,σ.motion f e) ≤ travel f P.card := by
  unfold motion travel
  rw [←sum_biUnion (σ.disjoint hx)]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨e,he,h⟩ := mem_biUnion.mp hi
  exact mem_range.mpr ((mem_Ico.mp h).2.trans
    (σ.G.bound _ ((σ.full _ hx).sub (from_picked he).2.1)))

theorem motion_at (f : ℕ → ℕ) (v : Bar) (hi : σ.src v ≤ i) (hj : i≤σ.dst v) :
    Sweep.gap (f (σ.src v)) (f i)≤σ.motion f v.2 := by
  have hh := (travel_bound f hi).trans (travel_mono f hj)
  have he : travel f (σ.src v) + σ.motion f v.2=travel f (σ.dst v) :=
    sum_range_add_sum_Ico _ (hi.trans hj)
  omega

def change (v : Bar) :=
  σ.motion (σ.table.low v.1) v.2 + σ.motion (σ.table.high v.1) v.2

theorem total_change : (∑ v∈bars P U κ,σ.change v) ≤ 156*U.card^2 := by
  rw [bars,sum_sigma]
  have he (X) (hx : X∈U) :
      (∑ e∈picked P X κ,σ.change ⟨X,e⟩) ≤ 2*78*U.card := by
    have ht := σ.table.variation σ.stable hx
    rw [mass] at ht
    simp only [change,sum_add_distrib]
    exact le_trans (Nat.add_le_add (σ.motion_le hx _) (σ.motion_le hx _)) ht
  apply (sum_le_sum he).trans_eq
  rw [sum_const,smul_eq_mul]
  ring

theorem one (hv : v₀∈bars P U κ) (hw : v₁∈bars P U κ)
    (ha : i∈σ.interval v₀.2) (hb : i∈σ.interval v₁.2) (he : v₀.1=v₁.1) : v₀=v₁ := by
  rcases v₀ with ⟨X,e⟩
  rcases v₁ with ⟨Y,f⟩
  change X=Y at he
  subst Y
  obtain ⟨hx,he⟩ := part_bar hv
  have hf := (part_bar hw).2
  by_cases hh : e=f
  · rw [hh]
  exact (disjoint_left.mp (σ.disjoint hx he hf hh) ha hb).elim

end Survey

namespace Survey
variable (σ : Survey P U κ)

def ties (v : Bar) := σ.table.depth (σ.src v)

theorem ties_eq (hv : v₀ ∈ bars P U κ) :
    σ.ties v₀ = ∑ Y∈U, if IsHit (railOf P Y κ) v₀.2.1 then 1 else 0 := by
  unfold ties Frame.depth
  apply sum_congr rfl
  intro Y _
  simp only [table,src,σ.G.right _ (σ.member hv).1,IsHit]
  congr 1

include σ

theorem contacts (hx : X∈U) (hy : Y∈U) :
    (∑ e∈picked P X κ, if IsHit (railOf P Y κ) e.1 then 1 else 0) ≤
      4+(if X=Y then (picked P X κ).card else 0) := by
  rw [←card_filter]
  split
  next => exact (card_filter_le ..).trans (by omega)
  next hn =>
    have hc : (X∩Y).card≤4 := by
      by_contra! he
      exact hn ((σ.full _ hx).same σ.reg.gen (σ.full _ hy) (by omega))
    rw [Nat.add_zero]
    apply le_trans _ hc
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      obtain ⟨he,hh⟩ := mem_filter.mp he
      have hm := (from_picked he).1
      exact mem_inter.mpr ⟨hm,rail_sound (σ.full _ hy) ((σ.full _ hx).sub hm) hh⟩
    intro e he f hf hh
    exact one_origin hx (mem_filter.mp he).1 (mem_filter.mp hf).1 hh

theorem total_ties :
    (∑ v∈bars P U κ,σ.ties v) ≤ 4*U.card^2+(bars P U κ).card := by
  rw [bars,sum_sigma,card_sigma,show 4*U.card^2=U.card*(U.card*4) by ring,
    ←smul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro X hx
  rw [sum_congr rfl (fun e he => σ.ties_eq (v₀:=⟨X,e⟩) (mem_sigma.mpr ⟨hx,he⟩)),sum_comm]
  apply (sum_le_sum fun Y hy => σ.contacts hx hy).trans
  simp [sum_add_distrib,hx]

end Survey

end Tint
end Directions.Wiring.Sectors
