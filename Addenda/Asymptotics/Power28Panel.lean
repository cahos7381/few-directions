module

public import Addenda.Asymptotics.Power28Tail

/-!
# Finite rich-packet bound including directions near vertical
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P T W : Finset ℂ} {B q t u r s : ℝ} {J U b i j : ℕ}

structure Panel (P T : Finset ℂ) (B q t r : ℝ) (i : ℕ) : Prop where
  strips : Strips P B q t
  cap : (codes P).card ≤ 2*P.card
  sub : T ⊆ codes P
  sep : BandGap.Apart T (t/q^2)
  grad : Gradual (codes P) T q t r i
  pos : 0 < r
  small : r ≤ 1
  fine : ∀ j ≤ i, Strips P B (r^(j+1)) t

def level (b J : ℕ) := Nat.log 2 (4*stripCharge*b+2*b+J) + 1

def cutoff (b J : ℕ) := (2^level b J)^10

theorem level_cost (b J : ℕ) :
    4*stripCharge*b+2*b+J ≤ 2^level b J :=
  (Nat.lt_pow_succ_log_self (by decide) _).le

def away (T : Finset ℂ) (t r : ℝ) (i : ℕ) :=
  T.filter fun d => dilate t r i < dist d (code I)

theorem Panel.away (h : Panel P T B q t r i) :
    ∃ Z, Roll P (Power28.away T t r i) Z B q t r i := by
  have hs : Power28.away T t r i ⊆ T := filter_subset _ _
  obtain ⟨Z,hZ⟩ := representatives (hs.trans h.sub)
  exact ⟨Z,h.strips,h.cap,hs.trans h.sub,h.sep.mono hs,hZ,h.grad.mono hs,h.pos,h.small,
    h.fine,fun _ hd => (mem_filter.mp hd).2⟩

theorem Panel.vertical (h : Panel P T B q t r i) (hd : dilate t r i * B ≤ s) (W : Finset ℂ)
    (j : ℕ) :
    front P (heavy P T q t ((2^j)^10)) W q t ⊆
      front P (above P (Power28.away T t r i) q t j) W q t ∪ steep P s := by
  rintro ⟨x,y⟩ he
  obtain ⟨hh,hk⟩ := mem_inter.mp he
  obtain ⟨d,hd',hp⟩ := mem_biUnion.mp hk
  obtain ⟨hd',hQ⟩ := mem_filter.mp hd'
  rcases lt_or_ge (dilate t r i) (dist d (code I)) with hm|hm
  · exact mem_union_left _ (mem_inter.mpr ⟨hh,mem_biUnion.mpr
      ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨hd',hm⟩,hQ.le⟩,hp⟩⟩)
  apply mem_union_right
  obtain ⟨hl,hc⟩ := mem_edges.mp hp
  obtain ⟨hx,hy,hne⟩ := (mem_long.mp hl).1
  have ht := h.strips.size.start
  have hie : t ≤ dilate t r i := by
    have hm := h.pos
    unfold dilate
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right ht.le (pow_le_one₀ (by positivity)
      (pow_le_one₀ h.pos.le h.small))
  have hh' : dist (code I) (code (x-y)) ≤ 2*dilate t r i := by
    rw [dist_comm] at hm
    exact (dist_triangle _ d _).trans (by linarith [(mem_node.mp hc).2,h.strips.size.scale])
  have hr := h.pos
  have hr' : 0 < dilate t r i := by unfold dilate; positivity
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩
  change |det I y-det I x| ≤ s
  rw [abs_sub_comm]
  exact (height_of_label norm_I hne hh').trans
    ((mul_le_mul_of_nonneg_left (h.strips.diam _ hx _ hy) hr'.le).trans hd)

theorem Panel.rich_cut (h : Panel P T B q t r i) (hW : Local P W u r J)
    (hu : Sparse P s U) (hs : 0 < s) (hs' : s ≤ 1)
    (hg : 32*t*B^3 ≤ u*s^4) (hd : dilate t r i * B ≤ s)
    (hu' : b^2*U ≤ P.card) (hi : r^(i+1) ≤ u) (hi' : P.card < 2^(i+1))
    (hb : 0 < b) (hlev : 4*stripCharge*b+2*b+J ≤ 2^j) (hjq : r^(j+1) ≤ q) :
    b*(front P (heavy P T q t ((2^j)^10)) W q t).card ≤ 4*P.card^2 := by
  obtain ⟨Z,hroll⟩ := h.away
  have htot := hroll.total hW hu hs hs' hg hu' hi hi' hb
    (show 2*b ≤ 2^j by omega) (show J ≤ 2^j by omega) hjq
  have hsub := (card_le_card (h.vertical hd W j)).trans (card_union_le ..)
  have hU : b*U ≤ P.card := (Nat.mul_le_mul_right U
    (Nat.le_self_pow (by decide : 2 ≠ 0) b)).trans hu'
  have hv : b*(steep P s).card ≤ P.card^2 := by
    linarith only [Nat.mul_le_mul_left b hu.steep,Nat.mul_le_mul_left P.card hU]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^j)
  linarith only [Nat.mul_le_mul_left (b*2^j) hsub,htot,
    Nat.mul_le_mul_right (P.card^2) (show 4*stripCharge*b ≤ 2^j by omega),
    Nat.mul_le_mul_left (2^j) hv]

theorem Panel.rich (h : Panel P T B q t r i) (hW : Local P W u r J)
    (hu : Sparse P s U) (hs : 0 < s) (hs' : s ≤ 1)
    (hg : 32*t*B^3 ≤ u*s^4) (hd : dilate t r i * B ≤ s)
    (hu' : b^2*U ≤ P.card) (hi : r^(i+1) ≤ u) (hi' : P.card < 2^(i+1))
    (hb : 0 < b) (hq : r ≤ q) :
    b*(front P (heavy P T q t (cutoff b J)) W q t).card ≤ 4*P.card^2 := by
  have hj := pow_le_pow_of_le_one h.pos.le h.small (show 1 ≤ level b J + 1 by omega)
  rw [pow_one] at hj
  exact h.rich_cut hW hu hs hs' hg hd hu' hi hi' hb (level_cost b J) (hj.trans hq)

end Directions.BandGap.Escape28.Power28

