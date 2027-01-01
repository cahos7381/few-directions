/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoWindow

/-!
# Motion control inside a common column block
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles

def time (P : Finset ℂ) (e : ℂ × ℂ) := tick P e.1 e.2

def End (e : ℂ × ℂ) (x : ℂ) : Prop := x = e.1 ∨ x = e.2

theorem Short.end_mem (h : Angles.Short P K e) (hx : End e x) : x ∈ P := by
  obtain ⟨hf,hs,_⟩ := mem_offDiag.mp h.1
  rcases hx with rfl|rfl
  · exact hf
  exact hs

theorem same_block (hs : 0 < S) (h : i/S = j/S) : delta i j < S := by
  have h₁ := (block_iff hs).mp h
  have h₂ := (block_iff hs).mp (rfl : j/S = j/S)
  rw [add_mul,one_mul] at h₁ h₂
  unfold delta
  omega

theorem nested_block (hd : S ∣ T) (h : i/S = j/S) : i/T = j/T := by
  obtain ⟨k,rfl⟩ := hd
  rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,h]

theorem lower_motion (hs : 0 < S) (hi : i/S = k) (hj : j/S = k) (x : ℂ) :
    Wiring.lower P i x ⊆ Wiring.lower P j x ∪ neighbors P S k x := by
  have h₁ := (block_iff hs).mp hi
  have h₂ := (block_iff hs).mp hj
  intro y hy
  obtain ⟨hy,ho⟩ := mem_filter.mp hy
  by_cases h : precedes P j y x
  · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
  apply mem_union_right
  refine mem_filter.mpr ⟨hy,?_,(block_iff hs).mpr ?_⟩
  · rintro rfl
    simp [precedes] at ho
  unfold precedes at h ho
  rw [tick_symm P x y]
  rcases ho with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · have h₅ : ¬j ≤ tick P y x := fun h' => h (Or.inl ⟨h₃,h'⟩)
    omega
  have h₅ : ¬tick P y x < j := fun h' => h (Or.inr ⟨h₃,h'⟩)
  omega

theorem block_motion (h : (neighbors P S k x).card ≤ C*S)
    (hs : 0 < S) (hi : i/S = k) :
    |place P i x - place P (k*S) x| ≤ (↑(C*S) : ℤ) := by
  have hj := Nat.mul_div_cancel k hs
  have h₁ := (card_le_card (lower_motion (P:=P) hs hi hj x)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left h _))
  have h₂ := (card_le_card (lower_motion (P:=P) hs hj hi x)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left h _))
  unfold place
  exact abs_le.mpr ⟨by omega,by omega⟩

def lane (P : Finset ℂ) (S : ℕ) (e : ℂ × ℂ) := key P S e.swap

theorem lane_eq (P : Finset ℂ) (S : ℕ) (e : ℂ × ℂ) :
    lane P S e = (time P e/S,start P S (time P e/S) e.2) := by
  simp only [lane,key,time,Prod.fst_swap,Prod.snd_swap,tick_symm P e.2 e.1]

theorem lane_of (hy : e.2=f.2) (ht : time P e/S=time P f/S) : lane P S e = lane P S f := by
  rw [lane_eq,lane_eq,ht,hy]

theorem time_of_lane (h : lane P S e = lane P S f) : time P e/S = time P f/S := by
  rw [lane_eq,lane_eq] at h
  exact (Prod.mk.inj h).1

structure Calm (P : Finset ℂ) (K C S : ℕ) (e : ℂ × ℂ) : Prop where
  short : Angles.Short P K e
  first : ¬Heavy P S C e
  second : ¬Heavy P S C e.swap

def width (C : ℕ) := 6*C+1

set_option maxHeartbeats 500000 in
theorem Calm.motion (hc : Rank.Projection.Clean P) (hs : 0 < S) (h : Calm P K C S e)
    (hl : lane P S e = (k,b)) (hi : i/S=k) (hx : End e x) :
    (↑(b*S) : ℤ) - ↑(3*C*S) ≤ place P i x ∧ place P i x < ↑(b*S+S) + ↑(3*C*S) := by
  have hm := Short.end_mem h.short hx
  have h₁ := mem_product.mp (boxed hc hs h.short.swap.1 hl h.second h.first)
  have hb : x ∈ Angles.box P S C k b := by
    rcases hx with rfl|rfl
    · exact h₁.2
    exact h₁.1
  have h₂ := mem_Icc.mp (mem_filter.mp hb).2
  have h₃ : (neighbors P S k x).card ≤ C*S := by
    have ht := (Prod.mk.inj hl).1
    change tick P e.2 e.1/S = k at ht
    rw [←ht]
    rcases hx with rfl|rfl
    · rw [tick_symm]
      exact not_heavy (e:=e) (C:=C) h.first hm
    simpa only [Prod.fst_swap,Prod.snd_swap] using not_heavy (e:=e.swap) (C:=C) h.second hm
  have h₄ := abs_le.mp (block_motion h₃ hs hi)
  rw [mul_assoc] at h₂ ⊢
  omega

theorem Calm.distance (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : Calm P K C S e) (hf : Calm P K C S f)
    (hl : lane P S e = lane P S f) (hi : i/S=time P f/S)
    (hx : End e x) (hy : End f y) :
    |place P i x - place P i y| ≤ (↑(width C*S) : ℤ) := by
  rw [lane_eq P S f] at hl
  obtain ⟨h₁,h₂⟩ := he.motion hc hs hl hi hx
  obtain ⟨h₃,h₄⟩ := hf.motion hc hs (lane_eq P S f) hi hy
  unfold width
  rw [add_mul,one_mul,mul_assoc]
  rw [mul_assoc] at h₁ h₂ h₃ h₄
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem Calm.nearby (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : Calm P K C S e) (hf : Calm P K C S f)
    (hl : lane P S e = lane P S f)
    (hr : r = place P (time P f) f.1 ∨ r = place P (time P f) f.2) :
    Nearby P (time P f) r (width C*S) e := by
  have h (x : ℂ) (hx : End e x) : place P (time P f) x-r ∈ Tail.axis (width C*S) := by
    apply mem_Icc.mpr
    apply abs_le.mp
    rcases hr with rfl|rfl
    · exact he.distance hc hs hf hl rfl hx (Or.inl rfl)
    exact he.distance hc hs hf hl rfl hx (Or.inr rfl)
  refine ⟨he.short.1,h _ (Or.inl rfl),h _ (Or.inr rfl),?_⟩
  exact (same_block hs (time_of_lane hl.symm)).le.trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end Directions.BandGap.Lift.TwoObserver
