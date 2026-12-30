module

public import Addenda.Asymptotics.Power28Mesh

/-!
# Remove the first crowded arcs and sum only newly appearing labels
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P G S : Finset ℂ} {B ρ α : ℝ} {b j J H M U : ℕ}

structure ArcData (P G : Finset ℂ) (B ρ α : ℝ) (b H : ℕ) : Prop where
  gen : General P
  size : 0 < P.card
  diam : ∀ x ∈ P, ∀ y ∈ P, ‖x-y‖ ≤ B
  fit : MeshFit B ρ α H
  clean : ∀ j : ℕ, 8*b ≤ 2^j → CleanAt P G α (8*mesh ρ j*B)
  sub : G ⊆ P
  good : 4*b*(P \ G).card ≤ P.card

theorem ArcData.arc_cost (h : ArcData P G B ρ α b H)
    (hb : 8*b ≤ 2^j) (hn : (divisor (j+1))^8 ≤ P.card)
    (hS : S ⊆ concentrated P ρ b (j+1))
    (hm : ∀ d ∈ S, (node (popular P b) (mesh ρ j) d).card ≤ M) :
    S.card ≤ 32*b^2*M := by
  have hsub : S ⊆ thick P b ((mesh ρ j)^2) (divisor (j+1)) := by
    rwa [concentrated,ite_eq_left hn,mesh_next] at hS
  have hB : 0 < B := by linarith [h.fit.low]
  have hh := hb.trans ((divisor_big j).trans (divisor_mono (Nat.le_succ j)))
  exact thick_cover h.gen h.size h.diam hB (h.clean j hb) h.sub h.good
    (pow_pos h.fit.pos _) hn (h.fit.mass_at j) hh (divisor_pos _) hsub hm

theorem ArcData.first (h : ArcData P G B ρ α b H) (hb : 8*b ≤ 2^J)
    (hs : Sparse P (mesh ρ J*B) U) :
    (concentrated P ρ b (J+1)).card ≤ 32*b^2*(b*U) := by
  rcases le_or_gt ((divisor (J+1))^8) P.card with hn|hn
  · have hsub : concentrated P ρ b (J+1) ⊆ codes P :=
      (concentrated_sub ..).trans (filter_subset _ _)
    obtain ⟨Z,hZ⟩ := representatives hsub
    apply h.arc_cost hb hn Subset.rfl
    intro d hd
    have hh := sparse_arc h.size h.diam (hZ _ hd).1 (pow_pos h.fit.pos _) hs b
    rwa [(hZ _ hd).2] at hh
  simp [concentrated,hn.not_ge]

theorem ArcData.later (h : ArcData P G B ρ α b H) (hb : 8*b ≤ 2^j) :
    2^j*(fresh (concentrated P ρ b) j).card ≤ 32*b^2*P.card := by
  rcases le_or_gt ((divisor (j+1))^8) P.card with hn|hn
  · have hn' := (Nat.pow_le_pow_left (divisor_mono (Nat.le_succ j)) 8).trans hn
    have hh : (fresh (concentrated P ρ b) j).card ≤ 32*b^2*(P.card/divisor j) := by
      apply h.arc_cost hb hn (show fresh (concentrated P ρ b) j ⊆ _ from sdiff_subset)
      intro d hd
      obtain ⟨hd,he⟩ := mem_sdiff.mp hd
      rw [Nat.le_div_iff_mul_le (divisor_pos _),mul_comm]
      exact free_at (concentrated_sub _ _ _ _ hd) he hn'
    have ht := Nat.mul_le_mul (divisor_big j) hh
    linarith only [ht,Nat.mul_le_mul_left (32*b^2) (Nat.mul_div_le P.card (divisor j))]
  simp [fresh,concentrated,hn.not_ge]

def trouble (P : Finset ℂ) (ρ : ℝ) (b J : ℕ) :=
  concentrated P ρ b (J+1) ∪ tower (concentrated P ρ b) (J+1) P.card

theorem ArcData.trouble_size (h : ArcData P G B ρ α b H)
    (hb : 8*b ≤ 2^J) (hJ : 128*b^3 ≤ 2^J)
    (hs : Sparse P (mesh ρ J*B) U) (hu : 64*b^4*U ≤ P.card) :
    b*(trouble P ρ b J).card ≤ P.card := by
  have hl (j) (hj : J+1 ≤ j) := h.later (hb.trans
    (Nat.pow_le_pow_right (by decide) ((Nat.le_succ J).trans hj)))
  have he := tower_sum hl P.card
  have ht : 2*b*(tower (concentrated P ρ b) (J+1) P.card).card ≤ P.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(J+1) by positivity)
    have hJ' : 128*b^3 ≤ 2^(J+1) := hJ.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ J))
    linarith only [Nat.mul_le_mul_left (2*b) he,Nat.mul_le_mul_right P.card hJ']
  unfold trouble
  linarith only [Nat.mul_le_mul_left b (card_union_le (concentrated P ρ b (J+1))
    (tower (concentrated P ρ b) (J+1) P.card)),ht,hu,Nat.mul_le_mul_left b (h.first hb hs)]

theorem covered_levels {d : ℂ} (hj : J+1 ≤ j) (hd : d ∈ concentrated P ρ b j) :
    d ∈ trouble P ρ b J := by
  have bound (k) (hk : d ∈ concentrated P ρ b k) : k ≤ P.card := by
    have hn : (divisor k)^8 ≤ P.card := by
      by_contra h
      simp [concentrated,h] at hk
    exact Nat.lt_two_pow_self.le.trans ((divisor_big k).trans
      ((Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hn))
  induction j, hj using Nat.le_induction with
  | base => exact mem_union_left _ hd
  | succ j hj ih =>
    by_cases he : d ∈ concentrated P ρ b j
    · exact ih he
    apply mem_union_right
    have hj' := bound _ hd
    refine mem_biUnion.mpr ⟨j-(J+1),mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le hj]
    exact mem_sdiff.mpr ⟨hd,he⟩

end Directions.BandGap.Escape28.Power28

