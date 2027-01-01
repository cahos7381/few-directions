/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CoarseCollar

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# A deterministic distribution function for individual ranks
-/

namespace Coarse

variable {G : ℝ → ℝ} {A B X Y H p q r t u v x y s d e h η ε δ ζ τ σ ρ S : ℝ}
  {T : Table} {f : ℕ → ℝ} {i j k a b n m w l z Q N U : ℕ}


def cdf (f : ℕ → ℝ) (a n : ℕ) (x : ℝ) := mass a n (fun i => f i < x)
def span (f : ℕ → ℝ) (a n : ℕ) := f (a+7*n/8)-f (a+n/8)

theorem cdf_mono (f : ℕ → ℝ) (a n : ℕ) : Monotone (cdf f a n) := by
  intro x y h
  exact div_le_div_of_nonneg_right (hits_imp fun i _ h₁ => lt_of_lt_of_le h₁ h)
    (Nat.cast_nonneg _)

theorem cdf_inc (f : ℕ → ℝ) (a n : ℕ) (h : x ≤ y) :
    inc (cdf f a n) x y = mass a n (fun i => x ≤ f i ∧ f i < y) := by
  have h₁ : (fun i => f i < y ∧ f i < x) = (fun i => f i < x) :=
    funext fun _ => propext (and_iff_right_of_imp fun hl => hl.trans_le h)
  have h₂ : (fun i => f i < y ∧ ¬f i < x) = (fun i => x ≤ f i ∧ f i < y) := by
    ext i
    rw [not_lt,and_comm]
  have he := hits_and (P:=fun i => f i < y) (Q:=fun i => f i < x) a n
  rw [h₁,h₂] at he
  unfold inc cdf mass
  rw [←sub_div,←he,add_sub_cancel_left]

theorem cdf_rank (hf : T.Fine a n δ) (ha : a ≤ i) (hi : i ≤ a+n) (hn : 0 < n) :
    ((i:ℝ)-a)/n-δ ≤ cdf T.f a n (T.f i) ∧
      cdf T.f a n (T.f i) ≤ ((i:ℝ)-a)/n := by
  let P := fun k => k ∈ bar a (i-a)
  let Q := fun k => T.f k < T.f i
  have hpre : hits P a n = (i:ℝ)-a := by
    have h := mass_bar (show Inside a n a (i-a) from ⟨le_rfl,by omega⟩)
    unfold mass at h
    have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Nat.cast_sub ha] at h
    exact (div_mul_cancel₀ _ hp).symm.trans ((congrArg (fun x : ℝ => x*n) h).trans
      (div_mul_cancel₀ _ hp))
  have hle : hits Q a n ≤ hits P a n := by
    refine hits_imp ?_
    intro k hk h
    obtain ⟨hl,_⟩ := mem_bar.mp hk
    exact mem_bar.mpr ⟨hl,by have : k < i := lt_of_not_ge fun h' => (T.mono h').not_gt h;omega⟩
  have hge : hits P a n ≤ hits Q a n + δ*n := by
    rw [←hits_and (Q:=Q)]
    refine add_le_add (hits_imp fun _ _ hx => hx.2) (le_trans ?_ (hf (T.f i)))
    refine hits_imp ?_
    intro k hk h
    have hlt := (mem_bar.mp h.1).2
    exact le_antisymm (T.mono (by omega : k ≤ i)) (le_of_not_gt h.2)
  rw [hpre] at hle hge
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact ⟨by
    rw [cdf,mass,le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    change (i:ℝ)-a-δ*n ≤ hits Q a n
    linarith only [hge],div_le_div_of_nonneg_right hle hp.le⟩

def Spread (f : ℕ → ℝ) (a n : ℕ) (η σ : ℝ) :=
  ∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ a+n → η*n ≤ (j:ℝ)-i →
    σ*span f a n < f j-f i

theorem Spread.modulus (hs : Spread f a n η σ) (hf : Monotone f) (hn : 0 < n)
    (hη : 1 ≤ η*n) : Modulus (cdf f a n) (σ*span f a n) (2*η) := by
  intro x y hx hy
  rw [cdf_inc f a n hx,mass,hits]
  obtain ⟨b,m,hi,he⟩ := (slice_half hf x y).bar_eq a n
  rw [he,bar_size,div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)]
  by_contra! hh
  have hm : 0 < m := by
    have : 0 < (m:ℝ) := by linarith only [hh,hη]
    exact_mod_cast this
  have hb : b ∈ bar b m := mem_bar.mpr ⟨le_rfl,by omega⟩
  have hu : b+m-1 ∈ bar b m := mem_bar.mpr ⟨by omega,by omega⟩
  rw [←he] at hb hu
  simp only [mem_filter] at hb hu
  have hl := hb.2.1
  have hr := hu.2.2
  have hw : η*n ≤ ((b+m-1:ℕ):ℝ)-b := by
    rw [Nat.cast_sub (by omega : 1 ≤ b+m),Nat.cast_add,Nat.cast_one]
    linarith only [hh,hη]
  have hfar := hs b _ hi.left (by omega : b ≤ b+m-1) (by have := hi.right;omega) hw
  linarith only [hl,hr,hfar,hy]

end Coarse

end Directions.BandGap.Lift.Polar
