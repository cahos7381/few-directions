module

public import Addenda.Asymptotics.Power28AnglePack
public import Addenda.Asymptotics.Power28Limit

/-!
# Charging crowded angular labels using all original edge weights
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Wiring

variable {P T W : Finset ℂ} {B q q₀ t u r ρ v : ℝ} {a i j l A D K : ℕ}

def busy (P : Finset ℂ) (v : ℝ) (K : ℕ) :=
  P.offDiag.filter fun e => K < (node (codes P) v (edgeCode e)).card

def remote (P W : Finset ℂ) (q v : ℝ) (K : ℕ) :=
  busy P v K ∩ (W ×ˢ P) ∩ long P q

theorem busy_cost (P W : Finset ℂ) (q v : ℝ) (K : ℕ) :
    (busy P v K).card ≤ (remote P W q v K).card + (P \ W).card*P.card + (short P q).card := by
  have hsub : busy P v K ⊆ remote P W q v K ∪ ((P \ W) ×ˢ P) ∪ short P q := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (mem_filter.mp he).1
    rcases le_or_gt (dist x y) q with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩)
    apply mem_union_left
    by_cases hw : x ∈ W
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr
        ⟨he,mem_product.mpr ⟨hw,hy⟩⟩,mem_long.mpr
        ⟨⟨hx,hy,hne⟩,by rwa [dist_eq_norm] at h⟩⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,hw⟩,hy⟩)
  have hh := ((card_le_card hsub).trans (card_union_le ..)).trans
    (Nat.add_le_add_right (card_union_le ..) _)
  rwa [card_product] at hh

theorem remote_sub :
    (remote P W q v K).image edgeCode ⊆ codes P := by
  intro d hd
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy,hne⟩ := (mem_long.mp (mem_inter.mp he).2).1
  exact code_sub_mem hx hy hne

theorem counted (hT : T ⊆ (remote P W q v K).image edgeCode)
    (ht : v ≤ t/q^2) :
    T.biUnion (assigned (remote P W q v K) edgeCode t) ⊆ front P (heavy P T q t K) W q t := by
  intro e he
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp he
  have hh : d ∈ heavy P T q t K := by
    refine mem_filter.mpr ⟨hd,?_⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (hT hd)
    have hb := (mem_inter.mp (mem_inter.mp hf).1).1
    exact ((mem_filter.mp hb).2).trans_le (card_le_card (node_mono _ _ ht))
  obtain ⟨he,he'⟩ := mem_filter.mp he
  have hm := remote_sub (mem_image_of_mem edgeCode he)
  obtain ⟨he,hl⟩ := mem_inter.mp he
  exact mem_inter.mpr ⟨(mem_inter.mp he).2,mem_biUnion.mpr
    ⟨d,hh,mem_edges.mpr ⟨hl,mem_node.mpr ⟨hm,he'⟩⟩⟩⟩

theorem fixed_panel (hs : Slack P B a q₀) (hreg : Regular P) (hb : 0 < B)
    (hu : 16*q₀ ≤ 1) (hr : 0 < r) (hrq : r ≤ q₀) (hq : 0 < q) (hqq : q ≤ q₀)
    (hl : r^(l+1) ≤ q) (hli : l ≤ i)
    (ht : T ⊆ codes P) (hsep : BandGap.Apart T (tooth r (i+1)/q^2))
    (hg : Gradual (codes P) T q (tooth r (i+1)) r i) :
    Panel P T B q (tooth r (i+1)) r i := by
  have hr' : 16*r ≤ 1 := by linarith
  have hu' : 16*q ≤ 1 := by linarith
  have hv := fine_size hr hr' (hli.trans (Nat.le_succ _))
  have hsz := change_radius hv.1 hl hu'
  have h4 := hv.2.trans (pow_le_pow_left₀ (by positivity) hl 4)
  refine ⟨make_strips (hs.mono hb hq hqq) hreg hb hsz h4,hs.cap,ht,hsep,hg,hr,
    by linarith,?_⟩
  intro j hj
  obtain ⟨h₁,h₂⟩ := fine_size hr hr' (hj.trans (Nat.le_succ _))
  have hsmall : r^(j+1) ≤ q₀ := by
    have hh := pow_le_pow_of_le_one hr.le (by linarith : r ≤ 1)
      (show 1 ≤ j+1 by omega)
    rw [pow_one] at hh
    exact hh.trans hrq
  exact make_strips (hs.mono hb (by positivity) hsmall) hreg hb h₁ h₂

def expense (l : ℕ) := 2*(2^(l+1))^2

theorem paid_panel (hs : Slack P B a q₀) (hreg : Regular P) (hb : 0 < B)
    (hu : 16*q₀ ≤ 1) (hp : 0 < ρ) (hρ : ρ < 1)
    (hrq : ρ^D ≤ q₀) (hq : 0 < q) (hqq : q ≤ q₀)
    (hl : (ρ^D)^(l+1) ≤ q) (hl' : l ≤ Nat.log 2 P.card)
    (hn : 2 ≤ P.card) (hv : v ≤ radius ρ (104*D) P.card) (W : Finset ℂ) (K : ℕ) :
    ∃ i ≥ Nat.log 2 P.card, ∃ T,
      let t := tooth (ρ^D) (i+1)
      Panel P T B q t (ρ^D) i ∧
      (remote P W q v K).card ≤ expense l*(front P (heavy P T q t K) W q t).card := by
  obtain ⟨hw,_,hN⟩ := size_of_log hn
  have hd := hs.cap.trans hN
  have hr : 0 < ρ^D := pow_pos hp _
  have hr' : 16*ρ^D ≤ 1 := by linarith
  obtain ⟨i,hi,hi',T,hT,hse,hg,hc⟩ := angle_pick (remote P W q v K) edgeCode remote_sub
    hr hr' hq (by linarith) hl hl' hw hd
  have hpan := fixed_panel hs hreg hb hu hr hrq hq hqq hl (hl'.trans hi)
    (hT.trans remote_sub) hse hg
  have hv' : v ≤ tooth (ρ^D) (i+1) := by
    apply hv.trans
    rw [radius,tooth,← pow_mul]
    apply pow_le_pow_of_le_one hp.le hρ.le
    linarith only [Nat.mul_le_mul_left D (show 4*(i+1+1) ≤ 104*Nat.log 2 P.card by omega)]
  have hv'' := hv'.trans (show tooth (ρ^D) (i+1) ≤ tooth (ρ^D) (i+1)/q^2 by
    linarith [hpan.strips.size.scale,hpan.strips.size.start])
  exact ⟨i,hi,T,hpan,hc.trans (Nat.mul_le_mul_left _ (card_le_card (counted hT hv'')))⟩

end Directions.BandGap.Escape28.Power28

