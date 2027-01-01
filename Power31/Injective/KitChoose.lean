/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitShape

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

theorem Pools.select (h : D.Stage n) (ht : D.FrameTime n Z S)
    (hc : Pools D n Z S C)
    (hw : D.W ⊆ W)
    (hp : D.aim Z S p) (hq : D.aim Z S q) (hr : D.aim Z S r)
    (hm : ∀ z, z=p ∨ z=q ∨ z=r → ∀ i : Fin 6,
      (D.miss W S (C i) z).card ≤ 2*D.width n) :
    ∃ f, D.Rack W Z S {p,q,r} f := by
  let U : Finset (people x L) := {p,q,r}
  let F := fun i => U.biUnion fun z => D.miss W S (C i) z
  let G := fun i => C i \ F i
  have hU : U.card ≤ 3 := by
    unfold U
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (by simp)))
  have hF (i) : (F i).card ≤ 6*D.width n := by
    apply le_trans card_biUnion_le
    have hh := sum_le_sum (s:=U) (fun z hz => hm z (by simpa only [U,mem_insert,
      mem_singleton] using hz) i)
    simp only [sum_const,smul_eq_mul] at hh
    exact hh.trans (by linarith only [Nat.mul_le_mul_right (D.width n) hU])
  have hG (i) : (Fintype.card (Fin 6)+2)*(2*D.width n) < (G i).card := by
    rw [Fintype.card_fin]
    have he : (C i).card - (F i).card ≤ (G i).card := le_card_sdiff _ _
    have hs := hc.size i
    have ht' := h.wide
    have hf := hF i
    omega
  have hpair : ∀ i j, i ≠ j → ∀ a ∈ G i, ∀ b ∈ G j, b ∉ D.avoid n a →
      D.Locked W S a b := by
    intro i j hij a ha b hb hab
    have ha' := (mem_sdiff.mp ha).1
    have hb' := (mem_sdiff.mp hb).1
    obtain ⟨hne,hv⟩ := hc.between hij ha' hb'
    exact (avoid_locks h ht (hc.good i a ha') (hc.good j b hb') hne hv hab).mono hw
  obtain ⟨f,hf,he⟩ := select_anchors p q G (D.avoid n) (2*D.width n) (D.Locked W S)
    (fun _ _ h => h.symm) (D.avoid_small n) hG hpair
  have h₀ (i) := mem_sdiff.mp (hf i).1
  refine ⟨f,ht.nonzero h,fun i => hc.box i _ (h₀ i).1,he,?_⟩
  intro z hz
  have hz' : z ∈ U := by simpa only [U,mem_insert,mem_singleton,Set.mem_insert_iff,
    Set.mem_singleton_iff] using hz
  have ha : D.aim Z S z := by
    rcases hz with rfl|rfl|hz
    · exact hp
    · exact hq
    exact (show z=r from hz).symm ▸ hr
  obtain ⟨i,j,k,hij,hik,hjk,hop⟩ := D.centers.opposite bounded hc.box ha
  refine ⟨i,j,k,hij,hik,hjk,?_⟩
  intro l hl
  obtain ⟨hne,hv⟩ := hop l hl _ (h₀ l).1
  refine ⟨hv,?_⟩
  by_contra hn
  exact (h₀ l).2 (mem_biUnion.mpr ⟨z,hz',mem_filter.mpr ⟨(h₀ l).1,hne,hv,hn⟩⟩)

theorem select_good (h : D.Stage n) (ht : D.FrameTime n Z S)
    (hp : D.aim Z S p) (hq : D.aim Z S q) (hr : D.aim Z S r)
    (hp' : D.Good n p) (hq' : D.Good n q) (hr' : D.Good n r) :
    ∃ f, D.Rack D.W Z S {p,q,r} f := by
  obtain ⟨C,hC⟩ := pools h ht
  refine hC.select h ht (Set.Subset.refl _) hp hq hr ?_
  rintro z (rfl|rfl|rfl)
  · exact miss_small h ht hC hp'
  · exact miss_small h ht hC hq'
  exact miss_small h ht hC hr'

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
