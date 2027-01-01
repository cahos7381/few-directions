/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.CloudTube

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

theorem triple (D : Kit x L) : ∃ v ∈ speeds x L, ∃ w ∈ speeds x L,
    ∃ z ∈ speeds x L, v ≠ w ∧ v ≠ z ∧ w ≠ z := by
  let f : Fin 6 → people x L := fun i => ⟨i.val,D.large.seen i⟩
  have hi : Injective f := fun _ _ he => Fin.ext (Int.ofNat_injective (congrArg Subtype.val he))
  have hh : Injective (along x L ∘ f) := (D.drawn.along_injective L).comp hi
  have ha (i : Fin 6) : (along x L ∘ f) i ∈ speeds x L :=
    subset_closure (Set.mem_range_self _)
  exact ⟨_,ha 0,_,ha 1,_,ha 2,hh.ne (by decide),hh.ne (by decide),hh.ne (by decide)⟩

abbrev momentAt (F : Packet D) (n : ℕ) (a : labels x L) :=
  whenAt x L a / F.size n

theorem signal (F : Packet D) (n : ℕ) (ha : joins x L p q a) :
    PairSignal.gap (F.point n p,F.point n q) ≠ 0 ∧
    PairSignal.time (F.point n p,F.point n q) = F.momentAt n a ∧
    PairSignal.value (F.point n p,F.point n q) = F.c n a := by
  have hg : PairSignal.gap (F.point n p,F.point n q) ≠ 0 :=
    sub_ne_zero.mpr ((D.drawn.along_injective L).ne (edge_ne ha))
  refine ⟨hg,PairCloud.signal_of_tangent (x:=fun i => high x L i/F.size n) ?_
    (F.eq n) p q a ha hg⟩
  intro i j a he
  rw [←sub_div,D.drawn.cross he]
  change _ = whenAt x L a / F.size n * _
  ring

theorem AlongLimit.in_tube (h : F.AlongLimit π) {V : Set MacroPoint} (ho : IsOpen V)
    (hv : Secants.central (π:Measure MacroPoint).support ⊆ V) :
    ∀ᶠ n in atTop, ∃ E : Finset (people x L), 8*(D.d+1)*E.card < F.N n ∧
      ∀ p, p ∉ E → |(F.point n p).1| ≤ 9/2 → F.point n p ∈ V := by
  let U : Set MacroPoint := Vᶜ ∩ {p | |p.1| ≤ 5}
  have hc : IsClosed U := ho.isClosed_compl.inter (isClosed_le continuous_fst.abs continuous_const)
  have hh : ∀ p ∈ (π:Measure MacroPoint).support, p ∉ U :=
    fun _ hp he => he.1 (hv ⟨hp,he.2⟩)
  filter_upwards [F.stages,h.few hc hh (show 0 < 1/(8*(D.d+1:ℝ)) by positivity)]
    with n hn hn'
  let E := (F.hits n U).subtype (fun i => i ∈ people x L)
  have he : E.card ≤ (F.hits n U).card := by
    unfold E
    rw [card_subtype]
    exact card_filter_le ..
  have he' : (E.card:ℝ) < 1/(8*(D.d+1:ℝ))*F.size n :=
    lt_of_le_of_lt (by exact_mod_cast he) hn'
  rw [one_div,inv_mul_eq_div,lt_div_iff₀' (by positivity)] at he'
  refine ⟨E,by exact_mod_cast he',?_⟩
  intro p hp hp'
  by_contra hm
  have hs : F.screened n p := screened_iff.mpr (hp'.trans (by norm_num))
  apply hp
  apply mem_subtype.mpr
  apply in_hits (on_screen hn hs)
  rw [site_of hs]
  exact ⟨hm,hp'.trans (by norm_num)⟩

theorem AlongLimit.no_arc (h : F.AlongLimit π) {G : ℝ → ℝ}
    (hg : Secants.Arc (speeds x L) (π:Measure MacroPoint).support G) : False := by
  obtain ⟨v,hv,w,hw,z,hz,h₁,h₂,h₃⟩ := triple D
  obtain ⟨Q,hQ,U,ho,hu,hs⟩ := hg.safe D.gap_pos (show (0:ℝ) < 1/4 by norm_num)
    hv hw hz h₁ h₂ h₃
  obtain ⟨n,hn,E,he,hU⟩ := (F.stages.and (h.in_tube ho hu)).exists
  obtain ⟨a,ha,ht,hbad⟩ := F.witness n Q hQ
  have ht' : |whenAt x L a| ≤ 2*F.N n := by linarith [hn.pos]
  obtain ⟨p,q,hp,hq,hej,hgap,hp',hq'⟩ := stock_pair hn.seen hn.starts ha ht' he
  have hb (r : people x L) (hr : |exposed a r| ≤ 3/2*F.N n) :
      |(F.point n r).1| ≤ 9/2 := by
    change |high x L r/F.size n| ≤ 9/2
    rw [abs_div,abs_of_pos (F.size_pos n),div_le_iff₀ (F.size_pos n)]
    linarith only [low r a,hr,ht,hn.pos]
  obtain ⟨_,htime,hvalue⟩ := F.signal n hej
  have htime' : |PairSignal.time (F.point n p,F.point n q)| ≤ 1 := by
    rw [htime,momentAt,abs_div,abs_of_pos (F.size_pos n),div_le_iff₀ (F.size_pos n),one_mul]
    exact ht
  have herr := PairSignal.safe_error
    (hs (show (F.point n p,F.point n q) ∈ U ×ˢ U from ⟨hU p hp (hb p hp'),hU q hq (hb q hq')⟩))
    (hb p hp') (hb q hq') hgap htime'
  rw [PairSignal.error,htime,hvalue] at herr
  exact herr.not_ge hbad

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
