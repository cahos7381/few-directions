/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareStop

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# A rank bound for all exits on a fixed block
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ}


def fails (b r s : ℕ) (E : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) : Prop :=
  lossAt b r s E f (chord f (2^s*b) (x/(2^s*b))) x

def flag (P : ℕ → Prop) (x : ℕ) : ℝ := if P x then 1 else 0

theorem flag_nonneg (P : ℕ → Prop) (x : ℕ) : 0 ≤ flag P x := by
  unfold flag
  split <;> norm_num

theorem sum_flag (P : ℕ → Prop) (F : Finset ℕ) :
    (∑ x ∈ F, flag P x) = ((F.filter P).card:ℝ) := by
  unfold flag
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem stopped_sum (hf : Monotone f) (hb : 0 < b) (hE : E ⊆ G)
    (hc : ∀ x ∈ E, passes M b r s f x) (hr : r ≤ s) (h : v=2^s*b) (i : ℕ) :
    (∑ x ∈ bar (i*v) v, flag (fails b r s E f) x) ≤
      82944*∑ x ∈ bar (i*v) v, profile M b r s G f x := by
  have hv : 0 < v := by rw [h];positivity
  have he (x : ℕ) (hx : x ∈ bar (i*v) v) :
      flag (fails b r s E f) x = flag (lossAt b r s E f (chord f v i)) x := by
    simp only [flag,fails,←h,(cell_iff hv).mp hx]
  rw [sum_congr rfl he,sum_flag]
  by_cases hex : ((bar (i*v) v).filter (lossAt b r s E f (chord f v i))).Nonempty
  · obtain ⟨x,hx⟩ := hex
    obtain ⟨hx,hxE,_⟩ := mem_filter.mp hx
    have hpass := hc x hxE s (mem_Icc.mpr ⟨hr,le_rfl⟩)
    dsimp only at hpass
    rw [←h,(cell_iff hv).mp hx] at hpass
    have hm := chord_pos hf hv hpass.1.1 hpass.2
    have hs := stopped hf hb hm hE hc h i
    rw [dev,div_self hm.ne',sub_self,zero_pow (by decide : 2 ≠ 0),
      mul_zero,zero_add] at hs
    exact hs
  rw [not_nonempty_iff_eq_empty.mp hex,card_empty,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => profile_nonneg ..)

theorem exits (hf : Monotone f) (hb : 0 < b) (hE : E ⊆ G)
    (hc : ∀ x ∈ E, passes M b r s f x) (hr : r ≤ s) :
    (∑ x ∈ range M, flag (fails b r s E f) x) ≤
      82944*∑ x ∈ range M, profile M b r s G f x := by
  let v := 2^s*b
  have hv : 0 < v := by unfold v; positivity
  have hz (x : ℕ) (_ : x ∈ range M) (hx : M < (x/v+1)*v) :
      flag (fails b r s E f) x = 0 := by
    apply ite_eq_right
    intro h
    have hpass := hc x h.1 s (mem_Icc.mpr ⟨hr,le_rfl⟩)
    exact hx.not_ge ((Nat.mul_le_mul_right v (by omega : x/v+1 ≤ x/v+5)).trans hpass.1.2)
  refine (le_sum_cells M hv _ (fun _ _ => flag_nonneg ..) hz).trans ?_
  have h₁ := sum_le_sum (s:=slots M 1 v) (fun i _ =>
    stopped_sum hf hb hE hc hr (show v=2^s*b from rfl) i)
  rw [←mul_sum] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (sum_cells_le M hv _
    (fun _ _ => profile_nonneg ..)) (by norm_num))

theorem no_exit (hf : Monotone f) (hb : 0 < b) (hE : x ∈ E)
    (hc : passes M b r s f x) (hr : r ≤ s) (hn : ¬fails b r s E f x) :
    SafePath M b r s f x := by
  intro t ht v i V
  have hs := hc s (mem_Icc.mpr ⟨hr,le_rfl⟩)
  have ht' := hc t ht
  have hp := chord_pos hf (show 0 < V by unfold V;positivity) hs.1.1 hs.2
  have hp' := chord_pos hf (show 0 < v by unfold v;positivity) ht'.1.1 ht'.2
  have hdev : |dev f (chord f V (x/V)) v i| < 1/2 :=
    lt_of_not_ge fun h => hn ⟨hE,t,ht,h⟩
  rw [dev,abs_lt] at hdev
  have h₁ := (lt_div_iff₀ hp).mp (show (1:ℝ)/2 < chord f v i/chord f V (x/V)
    by linarith only [hdev.1])
  have h₂ := (div_lt_iff₀ hp).mp (show chord f v i/chord f V (x/V) < 2
    by linarith only [hdev.2])
  exact ⟨ht'.1.1,ht'.1.2,ht'.2,hp',by linarith only [h₁],h₂.le⟩

end Directions.BandGap.Lift.Polar
