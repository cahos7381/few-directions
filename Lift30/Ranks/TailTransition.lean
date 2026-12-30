/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailBlocks

/-!
# A forbidden first drop in the proportion of a color
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

variable {ι : Type*} {c m k r B : ℕ} {g : Grid ι} {C : ι → Prop}

def omitted (g : Grid ι) (P : Finset ι) (r : ℕ) : ℕ :=
  ((P ×ˢ P).filter fun a => ¬localPair g r a).card

def test (P : Finset ι) (C : ι → Prop) (g : Grid ι) (r : ℕ) :=
  (((P.filter C) ×ˢ (P.filter fun x => ¬C x)).filter (localPair g r))

def Majority (P : Finset ι) (C : ι → Prop) : Prop := P.card < 2*(P.filter C).card

theorem test_large {P : Finset ι} (hp : P.card = 2*r+1) (hw : (P.filter C).card = r)
    (ho : 2*omitted g P m ≤ r^2) : r^2 ≤ 2*(test P C g m).card := by
  let A := (P.filter C) ×ˢ (P.filter fun x => ¬C x)
  have hb := card_filter_add_card_filter_not (s:=P) C
  have he : (P.filter fun x => ¬C x).card = r+1 := by omega
  have ha : A.card = r*(r+1) := by rw [card_product,hw,he]
  have hl : (A.filter fun a => ¬localPair g m a).card ≤ omitted g P m := by
    apply card_le_card
    intro a haa
    obtain ⟨haa,hn⟩ := mem_filter.mp haa
    obtain ⟨h₁,h₂⟩ := mem_product.mp haa
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1⟩,hn⟩
  have hs := card_filter_add_card_filter_not (s:=A) (localPair g m)
  change r^2 ≤ 2*(A.filter (localPair g m)).card
  rw [ha, show r*(r+1) = r^2+r by ring] at hs
  omega

def width (c B : ℕ) : ℕ := 2*B*(2*c+3)^2 + 1

theorem no_half {P : Finset ι} (hp : P.card = 2*r+1) (hr : width c B ≤ r)
    (ho : 2*omitted g P (c*r) ≤ r^2)
    (he : 2*(width c B+1)*exceptional g (width c B) C ((c+1)*r) B < r^2) :
    (P.filter C).card ≠ r := by
  intro hw
  let k := width c B
  have hk : c*r+k ≤ (c+1)*r := by rw [add_mul,one_mul]; exact Nat.add_le_add_left hr _
  have hs := test_large hp hw ho
  have hc : ∀ a ∈ test P C g (c*r), Mixed C a := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp ha).1
    exact ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  have hd := double_count B hc (g:=g) (fun a ha => (mem_filter.mp ha).2) hk
  have hpos : 1 ≤ r := le_trans (Nat.le_add_left ..) hr
  have hf : 2*((c+1)*r)+1 ≤ (2*c+3)*r := by
    linarith only [hpos]
  have hl : k*r^2 ≤ 2*B*(2*c+3)^2*r^2 + 2*(k+1)*exceptional g k C ((c+1)*r) B := by
    calc
      _ ≤ k*(2*(test P C g (c*r)).card) := Nat.mul_le_mul_left _ hs
      _ = 2*(k*(test P C g (c*r)).card) := by ring
      _ ≤ 2*(B*(2*((c+1)*r)+1)^2+(k+1)*exceptional g k C ((c+1)*r) B) :=
        Nat.mul_le_mul_left _ hd
      _ ≤ 2*(B*((2*c+3)*r)^2+(k+1)*exceptional g k C ((c+1)*r) B) := by gcongr
      _ = _ := by ring
  change 2*(k+1)*exceptional g k C ((c+1)*r) B < r^2 at he
  have hid : k*r^2 = 2*B*(2*c+3)^2*r^2 + r^2 := by dsimp [k,width]; ring
  omega

theorem step {P Q : Finset ι} (hs : P ⊆ Q)
    (hp : P.card = 2*r+1) (hq : Q.card = 2*(r+1)+1)
    (h : Majority P C) (ht : (Q.filter C).card ≠ r+1) : Majority Q C := by
  have hi : (P.filter C).card ≤ (Q.filter C).card := card_le_card (filter_subset_filter _ hs)
  unfold Majority at *
  omega

end Directions.BandGap.Lift.Tail
