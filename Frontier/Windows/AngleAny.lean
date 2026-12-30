/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleRadialSweep

/-!
# Near-angle estimates with a support triangle on either side
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {α ρ A₀ : ℝ} {J H : ℕ} {Z : Finset ℂ}

theorem ratio_sweep (h : (x,y) ∈ P.offDiag) (hu : u ∈ P) (hne : x ≠ u)
    (ht : length P (x,u) y*T ≤ (lines P).card)
    (hs : Support P A₀ L (x,y))
    (hz : z ∈ P) (he : Rich.combine (1-α) α (x,u) = z)
    (hc : x ≠ z → tick P x z = tick P x u)
    (hρ : 0 ≤ ρ) (hr : 64*(ρ*(32*A₀)^2) ≤ 1)
    (hu' : reach x u ≤ ρ*reach x y) (hz' : reach x z ≤ ρ*reach x y)
    (hl : Lens P S (length P (x,u) y*T) (tick P x y) (tick P x u) (ρ*(32*A₀)^2)) :
    (x,y) ∈ sweeps (ratioTest α) P S T L A₀ := by
  have hx : x ∈ P := (mem_offDiag.mp h).1
  refine mem_filter.mpr ⟨h,hs,u,hu,hne,ht,ρ,{x,u,z},hρ,hr,
    insert_subset hx (insert_subset hu (singleton_subset_iff.mpr hz)),?_,hl,?_⟩
  · intro p hp hh
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact (hh rfl).elim
    · exact ⟨rfl,hu'⟩
    exact ⟨hc hh,hz'⟩
  intro Q hq _
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hq (by simp),hq (by simp)⟩,he.symm ▸ hq (by simp : z ∈ _)⟩

theorem ratio_any (q D J L : ℕ) :
    ∃ M : ℕ, ∀ {P : Finset ℂ} {B S T : ℕ} {α A₀ : ℝ},
      α ≠ 0 → α ≠ 1 → 1 ≤ A₀ →
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      (B+1)^M < S → S ≤ P.card → S ≤ J*T →
      q*(sweeps (ratioTest α) P S T L A₀).card < P.card^2 := by
  let a := 4*(q+1)
  obtain ⟨M,h⟩ := ratio_flex (a*(radialPrice a L+1)) D J
  refine ⟨M+18*a+1,?_⟩
  intro P B S T α A₀ ha hb hA hc hl hd ht hs hj
  have hB := positive_bound hl (show 0 < P.card by omega)
  have ht₁ : (B+1)^M < S :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) ht
  have h₀ : 18*a*B ≤ P.card := by
    rw [pow_succ] at ht
    apply le_trans _ (ht.le.trans hs)
    exact Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.lt_pow_self (by omega)).le)
      (Nat.le_succ _)
  exact sweep_bound q hc hA hl h₀ (by omega) hs fun _ => h ha hb hc hl hd ht₁ hs hj

theorem line_sweep (h : (x,y) ∈ P.offDiag) (hu : u ∈ Z) (hx : x ∈ Z) (hne : x ≠ u)
    (ht : length P (x,u) y*T ≤ (lines P).card)
    (hs : Support P A₀ H (x,y))
    (hz : Z ⊆ P) (hk : K ≤ (ray Z x (code (u-x))).card)
    (hg : u ∈ neighborsOn P L x (code (u-x)))
    (hc : ∀ z ∈ Z, x ≠ z → tick P x z = tick P x u ∧ reach x z ≤ ρ*reach x y)
    (hρ : 0 ≤ ρ) (hr : 64*(ρ*(32*A₀)^2) ≤ 1)
    (hl : Lens P S (length P (x,u) y*T) (tick P x y) (tick P x u) (ρ*(32*A₀)^2)) :
    (x,y) ∈ sweeps (lineTest K L) P S T H A₀ := by
  refine mem_filter.mpr ⟨h,hs,u,hz hu,hne,ht,ρ,Z,hρ,hr,hz,hc,hl,?_⟩
  intro Q hq hq'
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hq hx,hq hu,hne⟩,hk.trans ?_,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hq hu,hne,rfl⟩,?_⟩⟩
  · exact card_le_card (filter_subset_filter _ hq)
  exact (card_le_card (filter_subset_filter _ (filter_subset_filter _ hq'))).trans
    (mem_filter.mp hg).2

theorem line_any (q D J L H : ℕ) :
    ∃ K₀ : ℕ, ∀ {P : Finset ℂ} {B S T K : ℕ} {A₀ : ℝ},
      1 ≤ A₀ → Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      K₀ ≤ K → K*B ≤ S → 0 < S → S ≤ P.card → S ≤ J*K*T →
      q*(sweeps (lineTest K L) P S T H A₀).card < P.card^2 := by
  let a := 4*(q+1)
  obtain ⟨K₀,h⟩ := line_transfer (a*(radialPrice a H+1)) D J L
  refine ⟨K₀+18*a,?_⟩
  intro P B S T K A₀ hA hc hb hd hk ht hs hn hj
  have h₀ : 18*a*B ≤ P.card :=
    (Nat.mul_le_mul_right _ (show 18*a ≤ K by omega)).trans (ht.trans hn)
  exact sweep_bound q hc hA hb h₀ hs hn fun _ => h hc hb hd (by omega) ht hs hn hj

end Directions.BandGap.Lift.Angles
