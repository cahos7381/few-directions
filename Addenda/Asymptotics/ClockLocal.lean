/-
Few Directions Project. Apache-2.0.
-/
module

public import Addenda.Asymptotics.ClockRounded
public import Directions.NearMinimum.ProgressionEnergy
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Local differences exclude large rounded additive energy

A set of small doubling cannot have many distinct short differences
if a linear fraction of the points can be separated vertically.
The deterministic row criterion only needs three local statistics.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Pointwise

namespace Directions.ClockPattern

open Dilations

variable {P Y U : Finset ℂ} {L B C K q H : ℕ}

def short (Y : Finset ℂ) (L : ℕ) : Finset ℂ :=
  (Y-Y).filter fun d => |d.im| ≤ L

def separated (U : Finset ℂ) (L : ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 2*(L:ℝ) < |x.im-y.im|

def busy (Y : Finset ℂ) (L : ℕ) :=
  Y.filter fun x => ∃ y ∈ Y, x ≠ y ∧ |x.im-y.im| ≤ L

def near (P : Finset ℂ) (L : ℕ) (r : ℝ) :=
  P.filter fun x => ∃ y ∈ P, x ≠ y ∧ |x.im-y.im| ≤ L ∧ x.re-y.re = r

theorem short_product (hu : U ⊆ Y) (hs : separated U L) :
    (short Y L).card*U.card ≤ (Y+Y-Y).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun t : ℂ × ℂ => t.1+t.2)
  · rintro ⟨d,x⟩ h
    obtain ⟨hd,hx⟩ := mem_product.mp h
    obtain ⟨a,ha,b,hb,he⟩ := mem_sub.mp (mem_filter.mp hd).1
    change d+x ∈ Y+Y-Y
    change a-b=d at he
    rw [← he,sub_add_eq_add_sub]
    exact sub_mem_sub (add_mem_add ha (hu hx)) hb
  rintro ⟨d,x⟩ h ⟨e,y⟩ h' he
  obtain ⟨hd,hx⟩ := mem_product.mp h
  obtain ⟨he',hy⟩ := mem_product.mp h'
  change d+x = e+y at he
  have hxy : x = y := by
    by_contra hn
    have ht := hs _ hx _ hy hn
    have hi := congrArg Complex.im he
    simp only [Complex.add_im] at hi
    rw [show x.im-y.im = e.im-d.im by linarith] at ht
    exact ht.not_ge ((abs_sub ..).trans (by
      rw [two_mul]
      exact add_le_add (mem_filter.mp he').2 (mem_filter.mp hd).2))
  subst y
  exact Prod.ext (add_right_cancel he) rfl

theorem short_bound (hy : Y.Nonempty) (hd : (Y-Y).card ≤ K*Y.card)
    (hu : U ⊆ Y) (hs : separated U L) (hq : Y.card ≤ q*U.card) :
    (short Y L).card ≤ K^3*q := by
  have hp : 0 < (Y.card : ℚ≥0) := Nat.cast_pos.mpr (card_pos.mpr hy)
  have hratio : ((Y-Y).card : ℚ≥0) / Y.card ≤ K :=
    (div_le_iff₀ hp).mpr (by exact_mod_cast hd)
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hy Y 2 1
  have ht : (Y+Y-Y).card ≤ K^3*Y.card := by
    rw [two_nsmul,one_nsmul] at h
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hratio _) hp.le)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_mul_pos_left ((card_pos.mpr hy).trans_le hq))
  exact (short_product hu hs).trans (ht.trans
    ((Nat.mul_le_mul_left _ hq).trans_eq (mul_assoc ..).symm))

theorem busy_sub (hy : Y ⊆ P) (L : ℕ) :
    busy Y L ⊆ (short Y L).biUnion fun d => near P L d.re := by
  intro x hx
  obtain ⟨hx,y,hy',hne,hd⟩ := mem_filter.mp hx
  refine mem_biUnion.mpr ⟨x-y,mem_filter.mpr ⟨sub_mem_sub hx hy',?_⟩,
    mem_filter.mpr ⟨hy hx,y,hy hy',hne,hd,?_⟩⟩
  · rwa [Complex.sub_im]
  rw [Complex.sub_re]

theorem local_obstruction (hp : 0 < P.card) (hy : Y ⊆ P) (hc : P.card ≤ C*Y.card)
    (hb : Y.card ≤ 2*(busy Y L).card) (hd : (Y-Y).card ≤ K*Y.card)
    (hu : U ⊆ Y) (hs : separated U L) (hq : Y.card ≤ q*U.card)
    (hn : ∀ r, (2*C*(K^3*q+1)) * (near P L r).card < P.card) : False := by
  have hpos := Nat.pos_of_mul_pos_left (hp.trans_le hc)
  have hsize := short_bound (card_pos.mp hpos) hd hu hs hq
  let Z := short Y L
  let W := 2*C*(K^3*q+1)
  have htotal : W*(busy Y L).card ≤ Z.card * P.card := by
    have hsub := (card_le_card (busy_sub hy L)).trans card_biUnion_le
    apply (Nat.mul_le_mul_left W hsub).trans
    rw [mul_sum]
    exact sum_le_card_nsmul _ _ _ fun _ _ => (hn _).le
  have hsmall : Z.card * P.card < (K^3*q+1)*P.card :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hsize) hp
  have hbig : (K^3*q+1)*P.card ≤ W*(busy Y L).card := by
    apply (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ hb))).trans
    unfold W
    exact le_of_eq (by ring)
  exact (htotal.trans_lt hsmall).not_ge hbig

/-- The first statistic follows from a linear bound on the height of
the row. The second asks that local point counts be tight at a typical
particle. The third excludes atoms of local velocity differences. -/
structure LocalRows (X : ℕ → Finset ℂ) : Prop where
  positive : ∀ᶠ T in atTop, 0 < (X T).card
  neighbours : ∀ C : ℕ, ∃ L : ℕ, ∀ᶠ T in atTop, ∀ Y ⊆ X T,
    (X T).card ≤ C*Y.card → Y.card ≤ 2*(busy Y L).card
  packing : ∀ C L : ℕ, ∃ q : ℕ, ∀ᶠ T in atTop, ∀ Y ⊆ X T,
    (X T).card ≤ C*Y.card → ∃ U ⊆ Y, separated U L ∧ Y.card ≤ q*U.card
  diffuse : ∀ L H : ℕ, ∀ᶠ T in atTop, ∀ r : ℝ, H*(near (X T) L r).card < (X T).card

theorem LocalRows.energy {X : ℕ → Finset ℂ} (h : LocalRows X) (C : ℕ) :
    ∀ᶠ T in atTop, C*additive (X T) < (X T).card^3 := by
  let K := 4096*(2*C)^10
  obtain ⟨L,hL⟩ := h.neighbours (8*C)
  obtain ⟨q,hq⟩ := h.packing (8*C) L
  filter_upwards [h.positive,hL,hq,h.diffuse L (2*(8*C)*(K^3*q+1))] with T hp hh hs hn
  by_contra! he
  obtain ⟨Y,hy,hc,hd⟩ := Progressions.extract hp he
  obtain ⟨U,hu,hsep,hsize⟩ := hs Y hy hc
  exact local_obstruction hp hy hc (hh Y hy hc) hd hu hsep hsize hn

theorem LocalRows.no_ratio {F : ℕ → Finset ℂ}
    (h : LocalRows (fun T => (F T).image snap)) (q B L : ℕ) :
    ∀ᶠ T in atTop, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → 2 ≤ (L:ℝ)*|a| → 2 ≤ (L:ℝ)*|b| →
      Set.InjOn Complex.re ↑(F T) → ∀ A ⊆ (F T) ×ˢ (F T),
      (∀ w ∈ A, ∃ z ∈ F T, a*w.1.re+b*w.2.re=z.re ∧ |a*w.1.im+b*w.2.im-z.im| ≤ B) →
      q*A.card < (F T).card^2 := by
  let R := q^2 * ((2*(B+2)+1)*(2*(L+2)+1))
  filter_upwards [h.energy R,h.positive] with T he hp a b ha hb hLa hLb hx A hs hA
  change R*additive ((F T).image snap) < ((F T).image snap).card^3 at he
  rw [card_image_of_injOn (snap_injective hx)] at he
  have hn : 0 < (F T).card := lt_of_lt_of_le hp card_image_le
  have hu := near_pairs hx ha hb hLa hLb hs hA
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left (q^2) hu).trans_lt
  convert Nat.mul_lt_mul_of_pos_left he hn using 1
  · unfold R; ring
  ring

end Directions.ClockPattern
