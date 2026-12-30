/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleScene

/-!
# Finite near-angle alternatives for fixed ratios and long lines
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {α ρ : ℝ} {J : ℕ} {Z : Finset ℂ}

theorem ratio_scene (h : (x,y) ∈ P.offDiag) (hu : u ∈ P) (hne : x ≠ u)
    (ht : length P (x,u) y*T ≤ (lines P).card)
    (hd : Doubles P x y) (hs : |slope x y| ≤ 1)
    (hz : z ∈ P) (he : Rich.combine (1-α) α (x,u) = z)
    (hc : x ≠ z → tick P x z = tick P x u)
    (hr : 64*ρ ≤ 1) (hu' : |(u-x).re| ≤ ρ*|(y-x).re|)
    (hz' : |(z-x).re| ≤ ρ*|(y-x).re|)
    (hl : Lens P S (length P (x,u) y*T) (tick P x y) (tick P x u) ρ) :
    (x,y) ∈ scenes (ratioTest α) P S T := by
  have hx : x ∈ P := (mem_offDiag.mp h).1
  refine mem_filter.mpr ⟨h,hd,hs,u,hu,hne,ht,ρ,{x,u,z},hr,
    insert_subset hx (insert_subset hu (singleton_subset_iff.mpr hz)),?_,hl,?_⟩
  · intro p hp hh
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact (hh rfl).elim
    · exact ⟨rfl,hu'⟩
    exact ⟨hc hh,hz'⟩
  intro Q hq _
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hq (by simp),hq (by simp)⟩,he.symm ▸ hq (by simp : z ∈ _)⟩

theorem ratio_near (q D J : ℕ) :
    ∃ M : ℕ, ∀ {P : Finset ℂ} {B S T : ℕ} {α : ℝ},
      α ≠ 0 → α ≠ 1 →
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      (B+1)^M < S → S ≤ P.card → S ≤ J*T →
      q*(scenes (ratioTest α) P S T).card < P.card^2 := by
  obtain ⟨M,h⟩ := ratio_flex (2*(q+1)*(2*(q+1)+1)) D J
  refine ⟨M,?_⟩
  intro P B S T α ha hb hc hl hd ht hs hj
  exact scene_bound q hc (by omega) hs fun _ => h ha hb hc hl hd ht hs hj

theorem line_scene (h : (x,y) ∈ P.offDiag) (hu : u ∈ Z) (hx : x ∈ Z) (hne : x ≠ u)
    (ht : length P (x,u) y*T ≤ (lines P).card)
    (hd : Doubles P x y) (hs : |slope x y| ≤ 1)
    (hz : Z ⊆ P) (hk : K ≤ (ray Z x (code (u-x))).card)
    (hg : u ∈ neighborsOn P L x (code (u-x)))
    (hc : ∀ z ∈ Z, x ≠ z → tick P x z = tick P x u ∧ |(z-x).re| ≤ ρ*|(y-x).re|)
    (hr : 64*ρ ≤ 1)
    (hl : Lens P S (length P (x,u) y*T) (tick P x y) (tick P x u) ρ) :
    (x,y) ∈ scenes (lineTest K L) P S T := by
  refine mem_filter.mpr ⟨h,hd,hs,u,hz hu,hne,ht,ρ,Z,hr,hz,hc,hl,?_⟩
  intro Q hq hq'
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hq hx,hq hu,hne⟩,hk.trans ?_,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hq hu,hne,rfl⟩,?_⟩⟩
  · exact card_le_card (filter_subset_filter _ hq)
  exact (card_le_card (filter_subset_filter _ (filter_subset_filter _ hq'))).trans
    (mem_filter.mp hg).2

theorem line_near (q D J L : ℕ) :
    ∃ K₀ : ℕ, ∀ {P : Finset ℂ} {B S T K : ℕ},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      K₀ ≤ K → K*B ≤ S → 0 < S → S ≤ P.card → S ≤ J*K*T →
      q*(scenes (lineTest K L) P S T).card < P.card^2 := by
  obtain ⟨K₀,h⟩ := line_transfer (2*(q+1)*(2*(q+1)+1)) D J L
  refine ⟨K₀,?_⟩
  intro P B S T K hc hb hd hk ht hs hn hj
  exact scene_bound q hc hs hn fun _ => h hc hb hd hk ht hs hn hj

end Directions.BandGap.Lift.Angles
