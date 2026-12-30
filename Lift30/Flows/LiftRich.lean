/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Occupancy.STRich

/-!
# The second moment of rich-line degrees with a cap

For a set of N labels the cost of discarding pairs whose joining line
has between k and H labels is at most 8HN + 1152N²/k. The cap is imposed
only on the lines being considered.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.BandGap.Lift
open _root_.Directions.ST

variable {D L : Finset ℂ} {k H : ℕ} {p q l : ℂ}

def mass (D L : Finset ℂ) := ∑ l ∈ L, (ST.degree D l)^2

def Secants (D L : Finset ℂ) : Prop :=
  ∀ l ∈ L, ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ Hit l p ∧ Hit l q

theorem layer (hs : Secants D L) (hk : 0 < k)
    (h₁ : ∀ l ∈ L, k ≤ ST.degree D l) (h₂ : ∀ l ∈ L, ST.degree D l < 2*k) :
    k*mass D L ≤ 4*k^2*D.card + 576*D.card^2 := by
  have hb : mass D L ≤ 2*k*ST.inc D L := by
    rw [mass,ST.sum_lines,mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [sq]
    exact Nat.mul_le_mul_right _ (h₂ _ hl).le
  calc
    _ ≤ k*(2*k*ST.inc D L) := Nat.mul_le_mul_left _ hb
    _ = 2*(k^2*ST.inc D L) := by ring
    _ ≤ 2*(2*k^2*D.card + 288*D.card^2) := Nat.mul_le_mul_left _ (ST.rich hk hs h₁)
    _ = _ := by ring

theorem dyadic (hs : Secants D L) (hk : 0 < k) (hh : k ≤ H)
    (h₁ : ∀ l ∈ L, k ≤ ST.degree D l) (h₂ : ∀ l ∈ L, ST.degree D l ≤ H) :
    k*mass D L + 4*k^2*D.card ≤ 8*k*H*D.card + 1152*D.card^2 := by
  suffices ∀ b : ℕ, H < k+b → k*mass D L + 4*k^2*D.card ≤ 8*k*H*D.card + 1152*D.card^2 from
    this (H+1) (by omega)
  intro b
  induction b generalizing k L with
  | zero => omega
  | succ b ih =>
    intro hb
    by_cases he : 2*k ≤ H
    · let A := L.filter fun l => ST.degree D l < 2*k
      let B := L.filter fun l => ¬ ST.degree D l < 2*k
      have hu : mass D L = mass D A + mass D B :=
        (sum_filter_add_sum_filter_not L _ _).symm
      have hA := layer (L:=A) (fun l hl => hs _ (mem_filter.mp hl).1) hk
        (fun l hl => h₁ _ (mem_filter.mp hl).1) (fun l hl => (mem_filter.mp hl).2)
      have hB := ih (L:=B) (k:=2*k) (fun l hl => hs _ (mem_filter.mp hl).1)
        (by omega) he (fun l hl => le_of_not_gt (mem_filter.mp hl).2)
        (fun l hl => h₂ _ (mem_filter.mp hl).1) (by omega)
      rw [hu]
      linarith only [hA,hB]
    have hA := layer hs hk h₁ (fun l hl => (h₂ l hl).trans_lt (lt_of_not_ge he))
    have hh' := Nat.mul_le_mul_right D.card (Nat.mul_le_mul_left (8*k) hh)
    linarith only [hA,hh',Nat.zero_le (D.card^2)]

theorem rich_mass (hs : Secants D L) (hk : 0 < k)
    (h₁ : ∀ l ∈ L, k ≤ ST.degree D l) (h₂ : ∀ l ∈ L, ST.degree D l ≤ H) :
    k*mass D L ≤ 8*k*H*D.card + 1152*D.card^2 := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨l,hl⟩
  · simp [mass]
  exact (Nat.le_add_right ..).trans (dyadic hs hk ((h₁ _ hl).trans (h₂ _ hl)) h₁ h₂)

def through (p q : ℂ) : ℂ :=
  let a := (p.im-q.im)/(p.re-q.re)
  ⟨a,a*p.re-p.im⟩

theorem through_left (p q : ℂ) : Hit (through p q) p := by
  simp [Hit,ST.val,through]

theorem through_right (h : p.re ≠ q.re) : Hit (through p q) q := by
  simp only [Hit,ST.val,through]
  have he := div_mul_cancel₀ (p.im-q.im) (sub_ne_zero.mpr h)
  linarith

def link (D : Finset ℂ) (p q : ℂ) := D.filter (Hit (through p q))

def crowded (D : Finset ℂ) (k H : ℕ) :=
  (D ×ˢ D).filter fun u => u.1.re ≠ u.2.re ∧
    k ≤ (link D u.1 u.2).card ∧ (link D u.1 u.2).card ≤ H

theorem crowded_size (D : Finset ℂ) (hk : 0 < k) (H : ℕ) :
    k*(crowded D k H).card ≤ 8*k*H*D.card + 1152*D.card^2 := by
  let L := (crowded D k H).image fun u => through u.1 u.2
  let T (l : ℂ) := (D.filter (Hit l)) ×ˢ (D.filter (Hit l))
  have hs : crowded D k H ⊆ L.biUnion T := by
    intro u hu
    have hv : through u.1 u.2 ∈ L := mem_image.mpr ⟨u,hu,rfl⟩
    obtain ⟨hu,hn,_⟩ := mem_filter.mp hu
    obtain ⟨hp,hq⟩ := mem_product.mp hu
    exact mem_biUnion.mpr ⟨_,hv,mem_product.mpr
      ⟨mem_filter.mpr ⟨hp,through_left ..⟩,mem_filter.mpr ⟨hq,through_right hn⟩⟩⟩
  have hc : (crowded D k H).card ≤ mass D L := by
    apply (card_le_card hs).trans
    exact card_biUnion_le.trans (by simp only [T,card_product,mass,ST.degree,sq]; exact le_rfl)
  refine (Nat.mul_le_mul_left _ hc).trans (rich_mass ?_ hk ?_ ?_)
  · intro l hl
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
    obtain ⟨hu,hn,_⟩ := mem_filter.mp hu
    obtain ⟨hp,hq⟩ := mem_product.mp hu
    exact ⟨_,hp,_,hq,ne_of_apply_ne _ hn,through_left ..,through_right hn⟩
  · intro l hl
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
    exact (mem_filter.mp hu).2.2.1
  intro l hl
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
  exact (mem_filter.mp hu).2.2.2

end Directions.BandGap.Lift
