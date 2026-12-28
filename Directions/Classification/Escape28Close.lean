module

public import Directions.Classification.Escape28Strong

/-!
# Uniform finite theorem excluding a positive proportion of extremely close pairs

The point and direction scale, parity split, crossing count, energy bound and
repeated-label book are all chosen inside the proof. Only fixed-scale strip
sparsity and a fixed gap below twice the number of points enter as assumptions.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28
open Wiring Wiring.Sectors

variable {P T : Finset ℂ} {q t B s r x : ℝ} {a L U K b C k p : ℕ}

def cutoff (b L : ℕ) := 73728*b^2*L^2+2

def nextWeight (b L : ℕ) := b*L*cutoff b L

def cost (a k : ℕ) := 22*a*k

def firstWeight (a k : ℕ) := nextWeight (cost a k) a

def lastWeight (a k : ℕ) := nextWeight (cost a k) (firstWeight a k)

def stripCost (a k : ℕ) := 768*(cost a k)^2*(firstWeight a k)^2

def closeLimit (a k p C : ℕ) := max
  (scaleLimit (3*cost a k) p (firstWeight a k) C)
  (recordLimit (cost a k) (lastWeight a k))

theorem Slack.mono (hs : Slack P B a s) (hb : 0 < B) (hp : 0 < q) (hq : q ≤ s) :
    Slack P B a q := by
  refine ⟨hs.general,hs.size,hs.isotropic,hs.two,hs.diam,?_,?_,hs.gap⟩
  · exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans hs.thin
  exact (pow_le_pow_left₀ hp.le hq _).trans hs.scale

theorem Sparse.mono (hs : Sparse P s U) (hq : q ≤ s) : Sparse P q U := by
  intro u hu x hx
  apply le_trans _ (hs u hu x hx)
  apply card_le_card
  intro y hy
  obtain ⟨hy,hd⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,hd.trans hq⟩

theorem nextWeight_le (hb : 0 < b) (L : ℕ) : L ≤ nextWeight b L := by
  have hi : 0 < cutoff b L := by unfold cutoff; omega
  exact (Nat.le_mul_of_pos_left L hb).trans (Nat.le_mul_of_pos_right _ hi)

theorem close_core (hs : Slack P B a q) (h : Strips P B q t) (hc : ¬ Chief P 2)
    (ht : T ⊆ codes P) (hsep : BandGap.Apart T (t/q^2))
    (hu : Sparse P q U) (hab : a ≤ b)
    (hU : 768*b^2*(nextWeight b a)^2*U ≤ P.card)
    (h₁ : b*((missing P T t).card+(unstable P (nextWeight b a) q t).card) ≤ P.card)
    (hn : recordLimit b (nextWeight b (nextWeight b a)) ≤ P.card) (hr : r ≤ t^2) :
    b*(closeSet P r).card ≤ 22*a*P.card := by
  have ha : 0 < a := lt_of_lt_of_le (by decide) hs.two
  have hb := ha.trans_le hab
  let L := nextWeight b a
  have hl : a ≤ L := nextWeight_le hb a
  have hl' : 0 < L := ha.trans_le hl
  have hUa : 768*b^2*a^2*U ≤ P.card :=
    (Nat.mul_le_mul_right U (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))).trans hU
  have hUb : b*U ≤ P.card := by
    have h₁ : b ≤ b^2 := by rw [sq]; exact Nat.le_mul_of_pos_right b hb
    have h₂ := (Nat.le_mul_of_pos_left (b^2) (by decide : 0 < 768)).trans
      (Nat.le_mul_of_pos_right _ (show 0 < a^2 by positivity))
    exact (Nat.mul_le_mul_right U (h₁.trans h₂)).trans hUa
  have hm : a*(missing P T t).card ≤ 3*P.card :=
    ((Nat.mul_le_mul hab (Nat.le_add_right _ _)).trans h₁).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have he := supply h.size hs ht hsep hm
  have hun : unstable P a q t ⊆ unstable P L q t := by
    intro x hx
    obtain ⟨hx,hv,hz⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hv.trans hl,hz⟩
  have h₁' := (Nat.mul_le_mul_left b
    (Nat.add_le_add_left (card_le_card hun) (missing P T t).card)).trans h₁
  have hc₁ : b*(tail P T q t a L).card ≤ 10*P.card^2 :=
    tail_bound h hsep ht hs.cap hu (R := cutoff b a) (Nat.le_add_left _ _)
      le_rfl (Nat.le_add_right _ _) hUa hUb h₁'
  have hc₂ : b*(tail P T q t L (nextWeight b L)).card ≤ 10*P.card^2 :=
    tail_bound h hsep ht hs.cap hu (R := cutoff b L) (Nat.le_add_left _ _)
      le_rfl (Nat.le_add_right _ _) hU hUb h₁
  have hd := strong_bound h.size hs hu hUb he hc₁
  have hw := close_weak_bound h.size hs hc ht hu hab hUb hr hc₂ hn
  have hsub : closeSet P r ⊆ closeSet P r ∩ weak P t L ∪ (P \ weak P t L) := by
    intro x hx
    by_cases hx' : x ∈ weak P t L
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,hx'⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hx'⟩)
  have hh := (card_le_card hsub).trans (card_union_le ..)
  linarith only [hd,hw,Nat.mul_le_mul_left b hh]

theorem close_bound (hs : Slack P B a (Real.exp (-(C:ℝ)))) (hg : Regular P)
    (hc : ¬ Chief P 2) (hb : 0 < B) (hC : 16*Real.exp (-(C:ℝ)) ≤ 1)
    (hk : 0 < k) (hp : 0 < p) (hu : Sparse P (Real.exp (-(C:ℝ))) U)
    (hU : stripCost a k*U ≤ P.card) (hn : closeLimit a k p C ≤ P.card)
    (hx : 0 ≤ x) (hx' : (P.card:ℝ) ≤ x^p) :
    k*(closeSet P (Real.exp (-x))).card ≤ P.card := by
  have ha : 0 < a := lt_of_lt_of_le (by decide) hs.two
  have hab : a ≤ cost a k :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 22)).trans (Nat.le_mul_of_pos_right _ hk)
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have h₀ : 0 < 3*cost a k := by unfold cost; positivity
  obtain ⟨q,t,h⟩ := isolate hs.cap h₀ hp hn₁ hx hx'
  obtain ⟨T,ht,hsep,hcost⟩ := h.pack (by linarith) h₀ hs.cap
  have hs' := hs.mono hb h.pos h.small
  have hsize := h.size hC
  have ht' := h.thin.trans (pow_le_pow_of_le_one h.pos.le (by linarith [h.small]) (by decide : 4 ≤ 8))
  have h' := make_strips hs' hg hb hsize ht'
  have hcost' : cost a k*((missing P T t).card+(unstable P (firstWeight a k) q t).card) ≤ P.card :=
    Nat.le_of_mul_le_mul_left (by rw [← mul_assoc]; exact hcost) (by decide : 0 < 3)
  have hh := close_core hs' h' hc ht hsep (hu.mono h.small) hab hU hcost' hn₂ h.lower
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 22*a by positivity)
  rwa [← mul_assoc]

end Directions.BandGap.Escape28
