/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleFees

/-!
# Loss at angular boundaries and changes of the minimizer
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)}

theorem border_charge (hc : Rank.Projection.Clean P) (hs : 0 < S) (hn : S ≤ P.card)
    (hd : (lines P).card ≤ D*P.card) (he : ∀ e ∈ E, Short P K e)
    (hb : ∀ e ∈ E, border S L (tick P e.1 e.2)) :
    E.card*S ≤ K*(D+1)*(2*L)*P.card^2 := by
  let J := range L ∪ Ico (S-L) S
  have hJ : J.card ≤ 2*L := by
    apply (card_union_le ..).trans
    rw [card_range,Nat.card_Ico]
    omega
  have hj (e) (h : e ∈ E) : tick P e.1 e.2%S ∈ J := by
    have hw := hb e h
    unfold border at hw
    have := Nat.mod_lt (tick P e.1 e.2) hs
    simp only [J,mem_union,mem_range,mem_Ico]
    omega
  have h := charge hc he (fun e h => short_block (he e h) S) hj
  rw [card_product] at h
  calc
    E.card*S ≤ K*(P.card*(bins (lines P).card S).card*J.card)*S := by gcongr
    _ = K*P.card*((bins (lines P).card S).card*S)*J.card := by ring
    _ ≤ K*P.card*((D+1)*P.card)*(2*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (bins_size hd hn)) hJ
    _ = _ := by ring

def failed (P : Finset ℂ) (S : ℕ) :=
  (P ×ˢ bins (lines P).card S).filter fun a => failure P S a.2 a.1

theorem failed_size (hc : Rank.Projection.Clean P) (hs : 0 < S) :
    (failed P S).card ≤ waste P.card*(P.card*(bins (lines P).card (S*S)).card) := by
  rw [←card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun a : ℂ × ℕ => (a.1,a.2/S))
  · intro a ha
    obtain ⟨hx,hk⟩ := mem_product.mp (mem_filter.mp ha).1
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have ht := Nat.div_le_div_right (c:=S) hk'
    rw [Nat.div_div_eq_div_mul] at ht
    exact mem_product.mpr ⟨hx,mem_range.mpr (Nat.lt_succ_of_le ht)⟩
  rintro ⟨x,b⟩ hb
  apply le_trans _ (failure_block hc (mem_product.mp hb).1 hs (bins (lines P).card S) b)
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨u,k⟩ hu
    obtain ⟨ha,he⟩ := mem_filter.mp hu
    obtain ⟨hx,hk⟩ := Prod.mk.inj he
    obtain ⟨hp,hf⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_product.mp hp).2,hk, hx ▸ hf⟩
  intro a ha b hb he
  exact Prod.ext (Prod.mk.inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)).1 he

theorem failure_charge (hc : Rank.Projection.Clean P) (hs : 0 < S) (hn : S*S ≤ P.card)
    (hd : (lines P).card ≤ D*P.card) (he : ∀ e ∈ E, Short P K e)
    (hb : ∀ e ∈ E, failure P S (tick P e.1 e.2/S) e.1) :
    E.card*S ≤ K*(D+1)*waste P.card*P.card^2 := by
  have h (e) (h : e ∈ E) : blockKey P S e ∈ failed P S :=
    mem_filter.mpr ⟨short_block (he e h) S,hb e h⟩
  let b := (bins (lines P).card (S*S)).card
  calc
    E.card*S ≤ K*((failed P S).card*S)*S := Nat.mul_le_mul_right _ (charge_block hc hs he h)
    _ ≤ K*(waste P.card*(P.card*b)*S)*S := by gcongr;exact failed_size hc hs
    _ = K*waste P.card*P.card*(b*(S*S)) := by ring
    _ ≤ K*waste P.card*P.card*((D+1)*P.card) := Nat.mul_le_mul_left _ (bins_size hd hn)
    _ = _ := by ring

end Directions.BandGap.Lift.Angles
