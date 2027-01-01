/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfRecord

/-!
# Charging all changes of the selected anchors
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


def spill (P : Finset ℂ) (S L M k : ℕ) (x : ℂ) :=
  ¬stable P (stash P S L M k x) (k*S) ((k+1)*S)

def loss (L M : ℕ) := width L M^2

theorem spill_block (hc : Rank.Projection.Clean P) (hs : 0 < S) (L M : ℕ) (x : ℂ)
    (J : Finset ℕ) (b : ℕ) :
    (J.filter fun k => k/S = b ∧ spill P S L M k x).card ≤ loss L M := by
  let U := roster P (b*S*S) ((b+1)*S*S) L M x
  let F := (U ×ˢ U).image fun e => tick P e.1 e.2/S
  have hF : F.card ≤ loss L M := by
    apply card_image_le.trans
    rw [card_product,←sq]
    exact Nat.pow_le_pow_left (roster_bound hc _ _ _ _ _) _
  apply le_trans _ hF
  apply card_le_card
  intro k hk
  obtain ⟨_,hb,hf⟩ := mem_filter.mp hk
  unfold spill stable stash at hf
  rw [hb] at hf
  by_contra hn
  exact hf fun u hu v hv ht =>
    hn (mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,(block_iff hs).mpr ht⟩)

def spills (P : Finset ℂ) (S L M : ℕ) :=
  (P ×ˢ bins (lines P).card S).filter fun a => spill P S L M a.2 a.1

theorem spill_count (hc : Rank.Projection.Clean P) (hs : 0 < S) :
    (spills P S L M).card ≤ loss L M*(P.card*(bins (lines P).card (S*S)).card) := by
  rw [←card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun a : ℂ × ℕ => (a.1,a.2/S))
  · intro a ha
    obtain ⟨hx,hk⟩ := mem_product.mp (mem_filter.mp ha).1
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have ht := Nat.div_le_div_right (c:=S) hk'
    rw [Nat.div_div_eq_div_mul] at ht
    exact mem_product.mpr ⟨hx,mem_range.mpr (Nat.lt_succ_of_le ht)⟩
  rintro ⟨x,b⟩ hb
  apply le_trans _ (spill_block hc hs L M x (bins (lines P).card S) b)
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨u,k⟩ hu
    obtain ⟨ha,he⟩ := mem_filter.mp hu
    obtain ⟨hx,hk⟩ := Prod.mk.inj he
    obtain ⟨hp,hf⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_product.mp hp).2,hk, hx ▸ hf⟩
  intro a ha b hb he
  exact Prod.ext (Prod.mk.inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)).1 he

theorem spill_charge (hc : Rank.Projection.Clean P) (hs : 0 < S) (hn : S*S ≤ P.card)
    (hd : (lines P).card ≤ D*P.card) (he : ∀ e ∈ E, Short P K e)
    (hb : ∀ e ∈ E, spill P S L M (tick P e.1 e.2/S) e.1) :
    E.card*S ≤ K*(D+1)*loss L M*P.card^2 := by
  have h (e) (h : e ∈ E) : blockKey P S e ∈ spills P S L M :=
    mem_filter.mpr ⟨short_block (he e h) S,hb e h⟩
  let b := (bins (lines P).card (S*S)).card
  calc
    E.card*S ≤ K*((spills P S L M).card*S)*S := Nat.mul_le_mul_right _ (charge_block hc hs he h)
    _ ≤ K*(loss L M*(P.card*b)*S)*S := by gcongr;exact spill_count hc hs
    _ = K*loss L M*P.card*(b*(S*S)) := by ring
    _ ≤ K*loss L M*P.card*((D+1)*P.card) := Nat.mul_le_mul_left _ (bins_size hd hn)
    _ = _ := by ring


end Directions.BandGap.Lift.Shelves
