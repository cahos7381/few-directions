/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowTally

/-!
# Triangle supply from bounded collinearity or one large conic
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

def Concentrated (P : Finset ℂ) : Prop :=
  ∃ X ⊆ P, General X ∧ OnConic X ∧ P.card ≤ 256*X.card

theorem small_tags (hp : Clean P) (hb : LineBound P B) (hn : 0 < P.card)
    (ht : 2*B < u) (hu : 4*64*toll (markWidth K) ≤ u) (hx : ¬Concentrated P) :
    64*(tagged P (markWidth K) u).card ≤ P.card^2 := by
  by_contra! hh
  obtain ⟨X,hX,hg,he⟩ := CapMarks.score_gain hb hp.sep hn (mark_pos _) ht hu hh.le
  exact hx ⟨X,hX.sub,hg,hX.conic,he.le⟩

theorem small_near (hp : Clean P) (hl : 0 < L) (hn : L ≤ P.card)
    (hm : (lines P).card ≤ D*P.card) (he : 128*(D+1)*H ≤ L) :
    64*(near P L H).card ≤ P.card^2 := by
  apply Nat.le_of_mul_le_mul_left _ hl
  linarith only [near_bound hp hl hn hm H,Nat.mul_le_mul_right (P.card^2) he]

theorem triangles (hp : Clean P) (hb : LineBound P B) (hw : Wide P)
    (hn : 2 ≤ P.card) (hm : (lines P).card ≤ D*P.card) (hx : ¬Concentrated P)
    (ht : 2*B < u) (hu : 4*64*toll (markWidth K) ≤ u) (hc : Scale B K u r s)
    (hh : 0 < H) (he : 576*D*r ≤ H) (ha : 128*(D+1)*H ≤ K*r)
    (hN : 128*((2*B+1)*(K*r)) ≤ P.card) :
    P.card^2 ≤ 256*((2*B+1)*(K*r))*(triSites P ((2*B+1)*(K*r))).card := by
  have he' : H ≤ K*r := (Nat.le_mul_of_pos_left _ (by positivity)).trans ha
  have hK := hh.trans_le he'
  have hm' : K*r ≤ P.card := ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*B+1)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 128))).trans hN
  have h₁ := small_tags hp hb (by omega) ht hu hx
  have h₂ := small_near hp hK hm' hm ha
  have h₃ := small_remaining hp hb hc hh (he'.trans hm') hm he
  have h₄ := bad_bound hp hb hK
  have h₅ := oriented hp hw hn
  have h₆ := split_count P (K*r) H (markWidth K) u
  have h₇ := Nat.mul_le_mul_right P.card hN
  have h₈ : 64*(2*((2*B+1)*(K*r))*P.card) ≤ P.card^2 := by linarith only [h₇]
  have h₉ : 64*(4*((2*B+1)*(K*r))*(triSites P ((2*B+1)*(K*r))).card) =
      256*((2*B+1)*(K*r))*(triSites P ((2*B+1)*(K*r))).card := by ring
  rw [← h₉]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₈, Nat.zero_le (P.card^2)]

theorem supply (B D : ℕ) (hd : 2 ≤ D) :
    ∃ L C N : ℕ, 0 < C ∧ ∀ P : Finset ℂ, Clean P → LineBound P B → Wide P →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬Concentrated P →
      count P * P.card ≤ C*(triSites P L).card := by
  let a := 1024*(D+1)
  let K := 128*(D+1)*a
  let u := 2*B+1+4*64*toll (markWidth K)
  obtain ⟨r,s,hc⟩ := scale B K u
  let L := (2*B+1)*(K*r)
  have hr := hc.pos
  have hD : 0 < D := by omega
  have hL : 0 < L := by unfold L K a; positivity
  refine ⟨L,D*(2*B+1)*(256*L),2+128*L,by positivity,?_⟩
  intro P hp hb hw hn hm hx
  have ht : P.card^2 ≤ 256*L*(triSites P L).card :=
    triangles hp hb hw (by omega) hm hx (by omega)
      (Nat.le_add_left ..) hc (show 0 < a*r by unfold a;positivity)
      (Nat.mul_le_mul_right _ (by unfold a;omega))
      (by rw [← mul_assoc]) (by change 128*L ≤ P.card;omega)
  rw [card_lines] at hm
  have hc' := (count_le hb).trans (Nat.mul_le_mul_right _ hm)
  calc
    _ ≤ D*(2*B+1)*P.card^2 := (Nat.mul_le_mul_right _ hc').trans_eq (by ring)
    _ ≤ D*(2*B+1)*(256*L*(triSites P L).card) := Nat.mul_le_mul_left _ ht
    _ = _ := (mul_assoc ..).symm

end Directions.BandGap.Lift.SpanCount
