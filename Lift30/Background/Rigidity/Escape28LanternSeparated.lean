module

public import Lift30.Background.Rigidity.Escape28LanternPass

/-!
# No positive fraction of the row can have uniformly discrete differences
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Escape28.Shift

open Dilations

variable {P U : Finset ℂ} {E : Finset (ℂ × ℂ)}
    {q D B H T : ℕ}

def delta (e : ℂ × ℂ) := e.2-e.1

theorem cauchy (he : E ⊆ P ×ˢ P) :
    E.card^2 ≤ (E.image delta).card*additive P := by
  let s := fun _ : ℂ => (1:ℝ)
  have hs : Valid s P := fun _ _ => one_ne_zero
  apply (image_bound E delta).trans
  apply Nat.mul_le_mul_left
  apply (energy_sub he delta).trans
  apply le_trans _ (same (Subset.refl P) hs)
  apply energy_mono
  intro x _ y _ h
  simp only [view,s,inv_one,one_smul,Prod.mk.injEq,and_true]
  exact h

theorem distinct (he : E ⊆ P ×ˢ P) (hq : P.card^2 ≤ q*E.card)
    (h : q^2*D*additive P < P.card^3) :
    D*P.card < (E.image delta).card := by
  by_contra! hc
  have hu := (cauchy he).trans (Nat.mul_le_mul_right _ hc)
  have hn : 0 < P.card := Nat.pos_of_ne_zero (by intro h'; rw [h'] at h; simp at h)
  linarith only [Nat.pow_le_pow_left hq 2,Nat.mul_le_mul_left (q^2) hu,
    Nat.mul_lt_mul_of_pos_left h hn]

def apart (U : Finset ℂ) (H : ℕ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, u ≠ v → 1 ≤ (H:ℝ)*|u.re-v.re| ∨ 1 ≤ (H:ℝ)*|u.im-v.im|

def floorBin (B H : ℕ) (x : ℝ) := ⌊(H:ℝ)*(x+B)⌋₊

theorem bin_range {x : ℝ} (hx : |x| ≤ B) (H : ℕ) :
    floorBin B H x ∈ range (2*B*H+1) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  have hs : 0 ≤ (H:ℝ)*(x+B) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hh : ((floorBin B H x):ℝ) ≤ 2*B*(H:ℝ) := by
    apply (Nat.floor_le hs).trans
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) H)]
  exact_mod_cast hh

theorem bin_gap {x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (he : floorBin B H x = floorBin B H y) :
    (H:ℝ)*|x-y| < 1 := by
  have h (t : ℝ) (ht : |t| ≤ B) :
      (floorBin B H t:ℝ) ≤ H*(t+B) ∧ (H:ℝ)*(t+B) < (floorBin B H t:ℝ)+1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith only [(abs_le.mp ht).1])),
      Nat.lt_floor_add_one _⟩
  have hu := h x hx
  have hv := h y hy
  rw [he] at hu
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H),← abs_mul]
  exact abs_lt.mpr ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩

theorem apart_card (h : apart U H) (hu : ∀ u ∈ U, |u.re| ≤ B ∧ |u.im| ≤ T) :
    U.card ≤ (2*B*H+1)*(2*T*H+1) := by
  let F := range (2*B*H+1) ×ˢ range (2*T*H+1)
  have he : F.card = (2*B*H+1)*(2*T*H+1) := by simp [F]
  rw [← he]
  apply card_le_card_of_injOn (fun u => (floorBin B H u.re,floorBin T H u.im))
  · exact fun u hm => mem_product.mpr ⟨bin_range (hu u hm).1 H,bin_range (hu u hm).2 H⟩
  intro u hm v hn hh
  by_contra hne
  rcases h u hm v hn hne with h'|h'
  · exact h'.not_gt (bin_gap (hu u hm).1 (hu v hn).1 (congrArg Prod.fst hh))
  exact h'.not_gt (bin_gap (hu u hm).2 (hu v hn).2 (congrArg Prod.snd hh))

theorem not_apart (he : E ⊆ P ×ˢ P) (hq : P.card^2 ≤ q*E.card)
    (h : q^2*D*additive P < P.card^3)
    (hb : ∀ p ∈ P, |p.re| ≤ B ∧ |p.im| ≤ T)
    (hd : (4*B*H+1)*(4*T*H+1) ≤ D*P.card) :
    ¬ apart (E.image delta) H := by
  intro hh
  have hu (u) (h : u ∈ E.image delta) : |u.re| ≤ ((2*B:ℕ):ℝ) ∧ |u.im| ≤ ((2*T:ℕ):ℝ) := by
    obtain ⟨e,he',rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb'⟩ := mem_product.mp (he he')
    have hx := hb _ ha
    have hy := hb _ hb'
    simp only [delta,Complex.sub_re,Complex.sub_im]
    push_cast
    constructor
    · exact ((abs_sub ..).trans (add_le_add hy.1 hx.1)).trans_eq (by ring)
    exact ((abs_sub ..).trans (add_le_add hy.2 hx.2)).trans_eq (by ring)
  have hn := apart_card hh hu
  exact (distinct he hq h).not_ge (hn.trans ((show (2*(2*B)*H+1)*(2*(2*T)*H+1) =
    (4*B*H+1)*(4*T*H+1) by ring).le.trans hd))

end Directions.BandGap.Escape28.Shift
