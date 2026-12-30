/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftPassage

/-!
# Finite exclusion of a dense family of separated stars
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap

variable {v u τ z c : ℤ → ℝ} {g : Tail.Grid ℤ} {δ : ℝ}
  {n m N B C H J : ℕ} {i j a b d e : ℤ} {Q F : ℤ → ℂ}


def inside (n : ℕ) (w : Four) := w.1 ∈ Tail.axis n ∧ w.2.1 ∈ Tail.axis n ∧
  w.2.2.1 ∈ Tail.axis n ∧ w.2.2.2 ∈ Tail.axis n

namespace Passage

variable (h : Passage g v u τ z c δ n N B C H J Q F)
include h

theorem size : ((Tail.axis n).image Q).card = 2*n+1 := by
  have hi := h.plot.injective.mono (show (Tail.axis n : Set ℤ) ⊆ Tail.axis N from
    axis_sub h.large)
  rw [card_image_of_injOn hi,Tail.size_axis]

theorem injective {A : Finset Four} (hA : ∀ w ∈ A, inside n w) :
    Set.InjOn (package Q) A := by
  have hi := h.plot.injective.mono (show (Tail.axis n : Set ℤ) ⊆ Tail.axis N from
    axis_sub h.large)
  rintro ⟨a,b,d,e⟩ hw ⟨x,y,w,t⟩ hv he
  obtain ⟨ha,hb,hd,hE⟩ := hA _ hw
  obtain ⟨hx,hy,hw',ht⟩ := hA _ hv
  simp only [package,Prod.mk.injEq] at he
  exact Prod.ext (hi ha hx he.1) (Prod.ext (hi hb hy he.2.1)
    (Prod.ext (hi hd hw' he.2.2.1) (hi hE ht he.2.2.2)))

theorem upper {W k : ℕ} (hD : 2*N+1 ≤ W*(2*n+1))
    (hk : threshold k W (2*B+1+J) ≤ 2*n+1) (hs : cutoff k W (2*B+1+J)*H ≤ 2*n+1)
    {A : Finset Four} (ha : ∀ w ∈ A, inside n w ∧
      Configuration (coords v u z N Q) ((Tail.axis n).image Q)
        (dictionary τ c B C N) (menu τ c B C N F) H (package Q w)) :
    k*A.card < (2*n+1)^4 := by
  let P := (Tail.axis n).image Q
  have hp : LineBound P (2*B+1+J) :=
    (h.plot.general.mono (image_mono _ (axis_sub h.large))).weaken (Nat.le_add_left _ _)
  have hg : ∀ t ∈ dictionary τ c B C N, (menu τ c B C N F t).card ≤ 2*B+1+J :=
    fun _ ht => (menu_size ht).trans (Nat.le_add_right _ _)
  have h₁ := (dict_size τ c B C N).trans hD
  rw [← h.size] at h₁ hk hs ⊢
  rw [← card_image_of_injOn (h.injective (fun w hw => (ha w hw).1))]
  apply configuration_few (C := coords v u z N Q) hp hg h₁ hk hs
  intro t ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  exact (ha w hw).2

theorem forbid {W k : ℕ} (hD : 2*N+1 ≤ W*(2*n+1))
    (hk : threshold k W (2*B+1+J) ≤ 2*n+1) (hs : cutoff k W (2*B+1+J)*H ≤ 2*n+1)
    (hB : 2*B+1 ≤ m) (hu : (unusual τ c 0 B N).card ≤ m)
    (hm : (2*n+1)^4 ≤ k*m^4) : ¬Stars v z δ n m := by
  rintro ⟨X,U,Y,Z,hx,hv,hy,hz,hf⟩
  have hh := survive_many g n hB hu hx.size hv.size hy.size hz.size
  apply (hm.trans (Nat.mul_le_mul_left k hh)).not_gt
  apply h.upper hD hk hs
  rintro ⟨a,b,d,e⟩ hw
  obtain ⟨ha,hb,hd,he,hg⟩ := survivor hw
  exact ⟨⟨hx.inside ha,hv.inside hb,hy.inside hd,hz.inside he⟩,
    h.count (hx.inside ha) (hv.inside hb) (hy.inside hd) (hz.inside he)
      (hf _ ha _ hb _ hd _ he) hg⟩

end Passage

end Directions.BandGap.Lift.Incidence
