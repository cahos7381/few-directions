/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintScreen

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

open Walking
variable {j k i t a₀ : ℤ} {y : Scene B} {ν : ProbabilityMeasure (Scene B)}

theorem test_zero (hL : 1 ≤ L) (M t c : ℝ) : Score.test L M t c far = 0 := by
  have he : Score.trim 0 = 0 := Score.trim_eq (by norm_num)
  change Score.cut (L*(20-t*Score.trim 0)) * _ = 0
  rw [he,mul_zero,sub_zero,Score.cut_zero (by linarith only [hL,le_abs_self (L*20)]),zero_mul]

theorem test_point (F : Packet D) (n : ℕ) (j : ℤ) (p : people x L) :
    Score.test L (Walking.center L x) (F.stamp n j) (F.speedMark n j) (F.point n p) =
      F.mask n j p * Score.residue (along x L p-Walking.center L x)
        (F.levelAt n j p) (F.speedMark n j) := by
  simp only [Score.test,point,Score.trim_eq (along_lt x L p).le,level_in,mask]
  rw [coefficient D.large.pos]
  congr 2
  unfold stamp size
  ring

theorem entry_off (F : Packet D) (n : ℕ) (j i : ℤ) (hi : i ∉ people x L) :
    entry (F.paint n (j,(system B).rank x j i)) = 0 := by
  have hs : source x j ((system B).rank x j i) ∉ people x L := by rwa [source_rank]
  rw [paint_entry,report,source_off x j _ hs,Score.residue,zero_mul,mul_zero,mul_zero]

def term (F : Packet D) (n : ℕ) (j i : ℤ) :=
  F.direction n j * F.factor n j *
    Score.test L (Walking.center L x) (F.stamp n j) (F.speedMark n j) (F.site n i)

theorem term_rank (hx : Nice L x) (h : F.Screen n) (hj : j ∈ F.span n) (i : ℤ) :
    F.term n j i = entry (F.paint n (j,(system B).rank x j i)) := by
  by_cases hi : i ∈ people x L
  · let p : people x L := ⟨i,hi⟩
    change F.term n j p = entry (F.paint n (j,(system B).rank x j p))
    rw [term,paint_entry,report,source_rank,
      source_signal hx j _ p (source_rank ..)]
    by_cases hp : F.screened n p
    · rw [site_of hp,test_point]
      ring
    have hm : F.mask n j p = 0 := by
      by_contra hg
      exact hp (h.on hj (h.wide j hj p hg))
    have he : F.site n p = far := by
      simp only [site,dite_eq_left p.property,Subtype.coe_eta,ite_eq_right hp]
    rw [he,test_zero D.large.one,hm]
    ring
  rw [entry_off F n j i hi,term,site,dite_eq_right hi,test_zero D.large.one,mul_zero]

theorem term_bounds (hx : Nice L x) (h : F.Screen n) (hj : j ∈ F.span n)
    (hi : F.term n j i ≠ 0) : i ∈ F.horizon n ∧ (system B).rank x j i ∈ F.span n := by
  have he : F.site n i ≠ far := by
    intro hh
    exact hi (by rw [term,hh,test_zero D.large.one,mul_zero])
  obtain ⟨p,rfl,hp,_⟩ := site_ne he
  refine ⟨on_screen h.stage hp,h.wide j hj p ?_⟩
  intro hz
  apply hi
  rw [term_rank hx h hj,paint_entry,source_rank,hz,zero_mul,zero_mul]

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
