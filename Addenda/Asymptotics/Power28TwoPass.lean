module

public import Addenda.Asymptotics.Power28Advance

/-!
# Two passages with fixed angular leakage paid per observer
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Wiring Wiring.Sectors

variable {P W : Finset ℂ} {B q t s ρ : ℝ} {a b A D D₀ D₁ D₂ L k U : ℕ}

def cost (a k : ℕ) := 32*a*k

def threshold (a k L : ℕ) :=
  recordLimit (cost a k) (cutoff (cost a k) (cutoff (cost a k) (a+waitLevel L)+waitLevel L))

theorem cost_pos' (ha : 0 < a) (hk : 0 < k) : 0 < cost a k := by
  unfold cost
  positivity

theorem kept_supply (hw : P.card < a*(weak P t a).card)
    (hm : cost a k*(P \ W).card ≤ P.card) (hk : 0 < k) :
    P.card ≤ 2*a*(W ∩ weak P t a).card := by
  have hc : weak P t a ⊆ (W ∩ weak P t a) ∪ (P \ W) := by
    intro x hx
    by_cases h : x ∈ W
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hx⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,h⟩)
  have he := (card_le_card hc).trans (card_union_le ..)
  have hh : 2*a ≤ cost a k :=
    (show 2*a ≤ 32*a by omega).trans (Nat.le_mul_of_pos_right _ hk)
  linarith only [hw,Nat.mul_le_mul_left a he,(Nat.mul_le_mul_right (P \ W).card hh).trans hm]

theorem combine {V : Finset ℂ} (hp : 0 < a)
    (hW : cost a k*(P \ W).card ≤ P.card)
    (hV : cost a k*(P \ V).card ≤ 16*a*P.card)
    (hc : cost a k*(closeSet P t ∩ (W ∩ V)).card ≤ 5*a*P.card) :
    k*(closeSet P t).card ≤ P.card := by
  have he : closeSet P t ⊆ (closeSet P t ∩ (W ∩ V)) ∪ (P \ W) ∪ (P \ V) := by
    intro x hx
    have hx' := (mem_filter.mp hx).1
    by_cases hv : x ∈ V
    · apply mem_union_left
      by_cases hw : x ∈ W
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_inter.mpr ⟨hw,hv⟩⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx',hw⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx',hv⟩)
  have hsub := ((card_le_card he).trans (card_union_le ..)).trans
    (Nat.add_le_add_right (card_union_le ..) _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 32*a by positivity)
  unfold cost at hW hV hc
  linarith only [hW,hV,hc,Nat.mul_le_mul_left (32*a*k) hsub,
    Nat.le_mul_of_pos_left P.card hp,Nat.zero_le P.card]

theorem two_pass (hs : Slack P B a q) (hreg : Regular P) (hc : ¬Chief P 2)
    (hb : 0 < B) (hu : 16*q ≤ 1) (hp : 0 < ρ) (hρ : ρ < 1)
    (hrq : ρ^D₀ ≤ q) (hD₀ : 0 < D₀)
    (hD₁ : loadCost (newCost a D₀) 0 ≤ D₁)
    (hD₂ : loadCost (newCost a D₁) 0 ≤ D₂)
    (hd₁ : D₀ ≤ D₁) (hd₂ : D₁ ≤ D₂)
    (hn : 2 ≤ P.card) (hk : 0 < k) (hn' : threshold a k L ≤ P.card)
    (hs₀ : Sparse P s U) (hs₁ : 0 < s) (hs₂ : s ≤ 1)
    (hs₃ : 32*ρ^(Nat.log 2 P.card)*B^3 ≤ s^4) (hs₄ : ρ^(Nat.log 2 P.card)*B ≤ s)
    (hs₅ : (cost a k)^2*U ≤ P.card) (h₀ : Sparse P q (P.card/(8*a)))
    (htrim : cost a k*(P \ kept P ρ 1 L).card ≤ P.card) :
    k*(closeSet P (radius ρ (newCost a D₂) P.card)).card ≤ P.card := by
  have ha : 0 < a := by have := hs.two; omega
  have hk' := cost_pos' ha hk
  have hr₁ := (pow_le_pow_of_le_one hp.le hρ.le hd₁).trans hrq
  have hr₂ := (pow_le_pow_of_le_one hp.le hρ.le hd₂).trans hr₁
  obtain ⟨t₀,ht₀,hw₀⟩ := initial hs hreg hb hu hp hρ hrq hn
  have hw := kept_supply hw₀ htrim hk
  obtain ⟨t₁,T₁,hsz₁,_,ht₁,hm₁,hf₁⟩ := advance hs hreg hb hu hp hρ hr₁ hn
    (cost_pos a hD₀) hD₁ hs₀ hs₁ hs₂ hs₃ hs₄ hs₅ hk' ht₀ a L
  have hw' := strong hsz₁ hs (inter_subset_left.trans (filter_subset _ _))
    hw h₀ (Nat.mul_div_le ..) hm₁ hf₁
  obtain ⟨t₂,T₂,hsz₂,hT₂,ht₂,hm₂,hf₂⟩ := advance hs hreg hb hu hp hρ hr₂ hn
    (cost_pos a (hD₀.trans_le hd₁)) hD₂ hs₀ hs₁ hs₂ hs₃ hs₄ hs₅ hk' ht₁ (cutoff (cost a k) (a+waitLevel L)) L
  have hc' := near hsz₂ hs (inter_subset_left.trans (filter_subset _ _)) hc hT₂
    h₀ (Nat.mul_div_le ..) hm₂ hf₂ ht₂ hn'
  exact combine ha htrim hw' hc'

end Directions.BandGap.Escape28.Power28

