/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePin

/-!
# Charging short lines to residue classes
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)} {Z : Finset (ℂ × ℕ)} {J : Finset ℕ}

def Short (P : Finset ℂ) (K : ℕ) (e : ℂ × ℂ) : Prop :=
  e ∈ P.offDiag ∧ Rich.occupancy P e.1 e.2 < K

theorem Short.swap (h : Short P K e) : Short P K e.swap := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h.1
  refine ⟨mem_offDiag.mpr ⟨hy,hx,hne.symm⟩,?_⟩
  have ht := h.2
  simp only [Rich.occupancy,Prod.fst_swap,Prod.snd_swap] at ht ⊢
  simpa only [Set.insert_comm e.2 e.1] using ht

def blockKey (P : Finset ℂ) (S : ℕ) (e : ℂ × ℂ) : ℂ × ℕ :=
  (e.1,tick P e.1 e.2/S)

def bill (P : Finset ℂ) (S : ℕ) (e : ℂ × ℂ) :=
  (blockKey P S e,tick P e.1 e.2%S)

theorem Short.direction (hc : Rank.Projection.Clean P) (h : Short P K e) :
    wrap (tilt P (tick P e.1 e.2)) = code (e.2-e.1) := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h.1
  have he : Wiring.Edge P (tick P e.1 e.2) e.1 e.2 := ⟨hx,hy,hne,rfl⟩
  rw [he.tilt_eq]
  rcases lt_or_gt_of_ne (hc.re_ne hx hy hne) with h|h
  · exact slope_code h
  rw [slope_symm,code_sub_swap]
  exact slope_code h

theorem bill_eq {f : ℂ × ℂ} (he : bill P S e = bill P S f) :
    e.1 = f.1 ∧ tick P e.1 e.2 = tick P f.1 f.2 := by
  simp only [bill,blockKey,Prod.mk.injEq] at he
  refine ⟨he.1.1,?_⟩
  have h := Nat.mod_add_div (tick P e.1 e.2) S
  rw [he.2,he.1.2,Nat.mod_add_div] at h
  exact h.symm

theorem charge (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Short P K e) (hz : ∀ e ∈ E, blockKey P S e ∈ Z)
    (hj : ∀ e ∈ E, tick P e.1 e.2%S ∈ J) : E.card ≤ K*(Z.card*J.card) := by
  rw [←card_product]
  apply card_le_mul_card_image_of_maps_to (f:=bill P S)
  · exact fun e h => mem_product.mpr ⟨hz e h,hj e h⟩
  intro b _
  let X := E.filter fun e => bill P S e = b
  change X.card ≤ K
  by_cases hh : X.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hh,card_empty]
    exact Nat.zero_le _
  obtain ⟨e,he'⟩ := hh
  obtain ⟨he₁,he₂⟩ := mem_filter.mp he'
  have hs := he e he₁
  apply le_trans _ ((Rich.mate_count P (mem_offDiag.mp hs.1).2.2).trans hs.2.le)
  apply card_le_card_of_injOn Prod.snd
  · intro f hf
    obtain ⟨hf₁,hf₂⟩ := mem_filter.mp hf
    have hs' := he f hf₁
    obtain ⟨h₁,h₂⟩ := bill_eq (hf₂.trans he₂.symm)
    refine mem_filter.mpr ⟨(mem_offDiag.mp hs'.1).2.1,?_⟩
    have hd := (hs'.direction hc).symm
    rw [h₂,h₁,hs.direction hc] at hd
    exact hd
  intro f hf g hg hh
  exact Prod.ext (bill_eq ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)).1 hh

theorem charge_block (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : ∀ e ∈ E, Short P K e) (hz : ∀ e ∈ E, blockKey P S e ∈ Z) :
    E.card ≤ K*(Z.card*S) := by
  simpa only [card_range] using
    charge hc he hz (fun _ _ => mem_range.mpr (Nat.mod_lt _ hs))

def bins (n S : ℕ) := range (n/S+1)

theorem bins_size (h : n ≤ D*m) (hs : S ≤ m) :
    (bins n S).card*S ≤ (D+1)*m := by
  rw [bins,card_range,add_mul,one_mul,add_mul,one_mul]
  exact Nat.add_le_add_right ((Nat.div_mul_le_self n S).trans h) S |>.trans
    (Nat.add_le_add_left hs _)

theorem short_bin (h : Short P K e) (S : ℕ) :
    tick P e.1 e.2/S ∈ bins (lines P).card S := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h.1
  have he : Wiring.Edge P (tick P e.1 e.2) e.1 e.2 := ⟨hx,hy,hne,rfl⟩
  have ht : tick P e.1 e.2 ≤ (lines P).card := by
    rw [card_lines]
    exact he.bound.le.trans card_image_le
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht))

theorem short_block (h : Short P K e) (S : ℕ) :
    blockKey P S e ∈ P ×ˢ bins (lines P).card S :=
  mem_product.mpr ⟨(mem_offDiag.mp h.1).1,short_bin h _⟩

end Directions.BandGap.Lift.Angles
