/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowOrder

/-!
# Pairs close in rank at an endpoint of their time block
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Wiring Wiring.Sectors Rank.Projection

namespace SpanCount

variable {P : Finset ℂ} {L D H : ℕ} {e : ℂ × ℂ}

def start (P : Finset ℂ) (L : ℕ) (e : ℂ × ℂ) := (tick P e.1 e.2 / L)*L

def Far (P : Finset ℂ) (L H : ℕ) (e : ℂ × ℂ) : Prop :=
  place P (start P L e) e.1 + (H : ℤ) ≤ place P (start P L e) e.2 ∧
  place P (start P L e + L) e.2 + (H : ℤ) ≤ place P (start P L e + L) e.1

def near (P : Finset ℂ) (L H : ℕ) :=
  (Rank.Projection.pairs P).filter fun e => e.1.re < e.2.re ∧ ¬ Far P L H e

theorem start_le_tick (P : Finset ℂ) (L : ℕ) (e : ℂ × ℂ) :
    start P L e ≤ tick P e.1 e.2 := Nat.div_mul_le_self ..

theorem tick_lt_end (hl : 0 < L) (P : Finset ℂ) (e : ℂ × ℂ) :
    tick P e.1 e.2 < start P L e + L := by
  have h := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self (tick P e.1 e.2/L))
  rwa [Nat.succ_eq_add_one,add_mul,one_mul] at h

theorem start_meeting (hl : 0 < L) (he : e.1.re < e.2.re) :
    meeting P (start P L e) (start P L e+L) e.1 e.2 :=
  ⟨he,start_le_tick ..,tick_lt_end hl ..⟩

theorem near_data (hp : Clean P) (hl : 0 < L) (he : e ∈ near P L H) :
    e.1 ∈ P ∧ e.2 ∈ P ∧ tick P e.1 e.2 < (lines P).card ∧
      place P (start P L e) e.1 < place P (start P L e) e.2 ∧
      place P (start P L e+L) e.2 < place P (start P L e+L) e.1 ∧ ¬Far P L H e := by
  obtain ⟨h,hx,hn⟩ := mem_filter.mp he
  obtain ⟨ha,hb,hd⟩ := mem_offDiag.mp (mem_filter.mp h).1
  have hh : Wiring.Edge P (tick P e.1 e.2) e.1 e.2 := ⟨ha,hb,hd,rfl⟩
  have ht := (meets_iff hp ha hb (Nat.le_add_right _ _)).mp (start_meeting hl hx)
  exact ⟨ha,hb,by rw [card_lines];exact hh.bound.trans_le card_image_le,ht.1,ht.2,hn⟩

def closeKey (P : Finset ℂ) (L H : ℕ) (e : ℂ × ℂ) : ℕ × ℂ × Bool × ℕ :=
  let a := start P L e
  let d := place P a e.2 - place P a e.1
  let b := place P (a+L) e.1 - place P (a+L) e.2
  (tick P e.1 e.2/L,e.1,if d < H then (true,d.toNat) else (false,b.toNat))

theorem closeKey_bound (hp : Clean P) (hl : 0 < L) (he : e ∈ near P L H) :
    closeKey P L H e ∈ range ((lines P).card/L+1) ×ˢ P ×ˢ
      (univ : Finset Bool) ×ˢ range H := by
  obtain ⟨ha,_,ht,h₁,h₂,hn⟩ := near_data hp hl he
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht.le)),
    mem_product.mpr ⟨ha,?_⟩⟩
  unfold Far at hn
  simp only [closeKey]
  split <;> simp only [mem_product,mem_univ,mem_range,true_and] <;> omega

theorem closeKey_inj (hp : Clean P) (hl : 0 < L) (H : ℕ) :
    Set.InjOn (closeKey P L H) (↑(near P L H) : Set (ℂ × ℂ)) := by
  intro e he f hf heq
  obtain ⟨_,he',_,he₁,he₂,_⟩ := near_data hp hl he
  obtain ⟨_,hf',_,hf₁,hf₂,_⟩ := near_data hp hl hf
  simp only [closeKey,Prod.mk.injEq] at heq
  obtain ⟨ha,hx,hk⟩ := heq
  have hb : start P L e = start P L f := congrArg (· * L) ha
  rw [hb,hx] at he₁ he₂ hk
  refine Prod.ext hx ?_
  split_ifs at hk <;> simp only [Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
    true_and,false_and] at hk
  · exact order_inj hp (start P L f) he' hf' (by omega)
  · exact order_inj hp (start P L f+L) he' hf' (by omega)

theorem near_bound (hp : Clean P) (hl : 0 < L) (hn : L ≤ P.card)
    (hm : (lines P).card ≤ D*P.card) (H : ℕ) :
    L*(near P L H).card ≤ 2*(D+1)*P.card^2*H := by
  have ht := card_le_card_of_injOn (closeKey P L H) (fun _ h => closeKey_bound hp hl h)
    (closeKey_inj hp hl H)
  rw [card_product,card_range,card_product,card_product,card_univ,Fintype.card_bool,
    card_range] at ht
  have hu : L*((lines P).card/L+1) ≤ (D+1)*P.card := by
    rw [mul_add,mul_one,add_mul,one_mul]
    exact Nat.add_le_add ((Nat.mul_div_le ..).trans hm) hn
  refine (Nat.mul_le_mul_left L ht).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hu).trans_eq (by ring)

end SpanCount

end Directions.BandGap.Lift

