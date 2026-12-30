/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoStrip

/-!
# Removing long targets from a rectangle without short witnesses
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo

variable {P : Flow Ω} {ω : Ω} {N R J T H q C : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y u v : ℤ} {X Y I : Finset ℤ} {E : Finset (ℤ × ℤ)} {A : Finset ℝ}


variable {B : ℕ}

def trim (P : Flow Ω) (ω : Ω) (Q : ℤ → ℂ) (N B : ℕ) (E : Finset (ℤ × ℤ)) :=
  E.filter fun p => ¬P.LongLine ω Q N B p.2 ∧ (P.crowd ω Q N p).card < B

theorem trim_bound (hd : P.Travelling ω) (he : E ⊆ P.exchanges ω N T)
    (hn : ∀ p ∈ E, ¬P.Duo ω Q N H p.1 p.2) (R B : ℕ) :
    E.card ≤ (P.trim ω Q N B E).card + (P.glitches ω N T R H).card +
      ((P.thick ω Q N T R H B).card+2*(P.missed ω Q N R B).card*(Tail.axis N).card) := by
  let L := P.trim ω Q N B E
  let M := P.glitches ω N T R H
  let W := P.thick ω Q N T R H B
  let V := P.missed ω Q N R B
  have hv : E ⊆ (L ∪ M) ∪ (W ∪ Tail.axis N ×ˢ V) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hm,hv,_⟩ := mem_filter.mp (he hp)
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    by_cases hr : P.Screen ω N R H x y
    · by_cases hb : B ≤ (P.crowd ω Q N (x,y)).card
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he hp,hr,hn _ hp,hb⟩))
      by_cases hh : P.LongLine ω Q N B y
      · exact mem_union_right _ (mem_union_right _ (mem_product.mpr
          ⟨hx,mem_filter.mpr ⟨hy,hh,fun hg => hn _ hp (duo_of_triple hd hr hv hg)⟩⟩))
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hh,lt_of_not_ge hb⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he hp,hr⟩))
  apply ((card_le_card hv).trans (card_union_le ..)).trans
  apply Nat.add_le_add (card_union_le ..)
  apply (card_union_le ..).trans
  rw [card_product,mul_comm (Tail.axis N).card, two_mul,add_mul]
  change W.card + V.card * (Tail.axis N).card ≤
    W.card + (V.card * (Tail.axis N).card + V.card * (Tail.axis N).card)
  omega

theorem many_trim (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (ha : ∀ i, P.speed ω i ∈ A) (q C : ℕ) :
    ∃ H : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {N J : ℕ} {E : Finset (ℤ × ℤ)}
      {Q D : ℤ → ℂ} {G : Set ℂ}, N ≤ n → P.RayPlot ω J N Q D G → P.Faithful ω Q N →
      E ⊆ P.exchanges ω N n → n^2 ≤ q*E.card → (∀ p ∈ E, ¬P.Duo ω Q N H p.1 p.2) →
      n^2 ≤ 4*q*(P.trim ω Q N (n/(C+1)) E).card := by
  let d := 2*(C+1)
  let L := d*3^2*7 + 4*d^2*3^3*7
  obtain ⟨R,⟨H,hH⟩,hr⟩ := ((glitches_small hd hs he ha (4*q)).and
    (eventually_gt_atTop (4*q*L))).exists
  have hr₀ := Nat.zero_lt_of_lt hr
  refine ⟨H,?_⟩
  filter_upwards [hH,eventually_ge_atTop R,eventually_ge_atTop (C+1)] with n hn hR hC
  intro N J E Q D G hN hp hf hE hq ht
  let B := n/(C+1)
  have hn₀ := hr₀.trans_le hR
  have hu : R*(Tail.axis (N/R+1)).card ≤ 7*n := by
    rw [Tail.size_axis]
    exact bins hR (by omega)
  have hh := bills hn₀ (fair_cut C hC).2
    (show (Tail.axis N).card ≤ 3*n by rw [Tail.size_axis];omega) hu
    (hp.thick_bound hd hf hr₀ n H B) (hp.misses_bound hr₀ B)
  let F := (P.thick ω Q N n R H B).card+2*(P.missed ω Q N R B).card*(Tail.axis N).card
  have hb : 4*q*F < n^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=R)
    calc
      _ = 4*q*(R*F) := by ring
      _ ≤ 4*q*(L*n^2) := Nat.mul_le_mul_left _ hh
      _ = 4*q*L*n^2 := by ring
      _ < R*n^2 := Nat.mul_lt_mul_of_pos_right hr (by positivity)
  have h₁ := Nat.mul_le_mul_left (4*q) (trim_bound hd hE ht R B)
  change 4*q*E.card ≤ 4*q*(_+_+F) at h₁
  rw [mul_add,mul_add,mul_assoc 4 q E.card] at h₁
  have h₂ := hn N hN
  change n^2 ≤ 4*q*(P.trim ω Q N B E).card
  omega

end Flow

end Directions.BandGap.Lift.Rank.Wild
