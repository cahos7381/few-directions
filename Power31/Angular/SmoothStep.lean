/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SmoothCost

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Local control implies the recursion for squared chord deviation
-/

variable {a b n m i j t c u v w k l z y C A B N M : ℕ} {f : ℕ → ℝ}
  {p q d e g α β ρ H δ D : ℝ} {R : ℝ → ℝ} {T : Table} {P : Finset ℂ}

namespace Smooth


structure Scheme (H : ℝ) where
  z : ℕ
  size : ℕ
  δ : ℝ
  ε : ℝ
  D : ℝ
  delta : 0 < δ
  pos : 0 < ε
  small : ε ≤ radius
  coarse : ∀ {T : Table} {a n : ℕ}, size ≤ n →
    T.Sample a ((2*z+1)*n) H → T.Fine a ((2*z+1)*n) δ →
    T.E a ((2*z+1)*n) ≤ δ → flat T.f (a+z*n) n ≤ ε
  smooth : ∀ {T : Table} {a n : ℕ}, size ≤ n → T.Sample a n H →
    flat T.f a n ≤ ε → T.E a n ≤ ε → ∃ R, Control T a n D R

theorem scheme_exists (hs : SmoothControl) (hc : CoarseFlat) (hH : 1 ≤ H) :
    Nonempty (Scheme H) := by
  obtain ⟨ε,D,N,he,_,hs⟩ := hs H radius hH radius_pos radius_small
  obtain ⟨z,M,δ,hδ,hc⟩ := hc H (min ε radius) hH (lt_min he radius_pos)
  refine ⟨⟨z,N+M,δ,min ε radius,D,hδ,lt_min he radius_pos,min_le_right ..,?_,?_⟩⟩
  · intro T a n hn h₁ h₂ h₃
    exact hc (by omega : M ≤ n) h₁ h₂ h₃
  intro T a n hn hsample hflat herr
  obtain ⟨R,h₁,h₂,h₃⟩ := hs (by omega : N ≤ n) hsample
    (hflat.trans (min_le_left ..)) (herr.trans (min_le_left ..))
  exact ⟨R,h₁,h₂,h₃⟩

namespace Scheme

variable (s : Scheme H)

def price := finePrice s.D + 1/s.ε^2 + 1/s.δ^2

theorem nonneg : 0 ≤ s.price := by
  unfold price
  have := finePrice_nonneg s.D
  positivity

theorem ordinary (T : Table) (hi : offset s.z ≤ i)
    (hM : (i+offset s.z+1)*v ≤ T.M) :
    finePrice s.D*T.E ((i-4)*v) (9*v)^2 ≤ joint T s.z s.price i v := by
  have hp : finePrice s.D ≤ s.price := by
    unfold price
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  unfold joint
  rw [local_zero_eq T hi hM]
  exact mul_le_mul hp (le_add_of_nonneg_right (localCost_nonneg ..)) (sq_nonneg _) s.nonneg

theorem threshold {ε x z : ℝ} (he : 0 < ε) (hx : x^2 ≤ z) (hp : 1/ε^2 ≤ D)
    (h : D*z < 1) : x ≤ ε := by
  have hz := (sq_nonneg x).trans hx
  have hh := ((mul_le_mul_of_nonneg_right hp hz).trans_lt h)
  rw [one_div,inv_mul_lt_iff₀ (by positivity : 0 < ε^2),mul_one] at hh
  by_contra! h'
  exact (pow_le_pow_left₀ he.le h'.le 2).not_gt (hx.trans_lt hh)

theorem small_cost (T : Table) (hi : offset s.z ≤ i)
    (hM : (i+offset s.z+1)*v ≤ T.M) (hp : joint T s.z s.price i v < 1) :
    T.E ((i-4)*v) (9*v) ≤ s.ε ∧
    T.E ((i-offset s.z)*v) ((2*s.z+1)*(9*v)) ≤ s.δ := by
  have h₀ := finePrice_nonneg s.D
  have h₁ : 1/s.ε^2 ≤ s.price := by
    unfold price
    exact (le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right (by positivity))
  have h₂ : 1/s.δ^2 ≤ s.price := by
    unfold price
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨threshold s.pos ?_ h₁ hp,threshold s.delta ?_ h₂ hp⟩
  · rw [←local_zero_eq T hi hM]
    exact le_add_of_nonneg_right (localCost_nonneg ..)
  rw [←localCost_eq T hi hM]
  exact le_add_of_nonneg_left (localCost_nonneg ..)


theorem step (hw : 0 < w) (hi : offset s.z ≤ i) (hv : v=L*(K*w))
    (hM : (i+offset s.z+1)*v ≤ T.M) (hn : s.size ≤ 9*v)
    (hsample : T.Sample ((i-4)*v) (9*v) H)
    (hbig : T.Sample ((i-offset s.z)*v) ((2*s.z+1)*(9*v)) H)
    (hfine : T.Fine ((i-offset s.z)*v) ((2*s.z+1)*(9*v)) s.δ)
    (hj : j ∈ bar (i*L) L) :
    ∃ y ∈ bar ((j-4)*K) (9*K),
      nine T.f (K*w) j ^ 2 ≤ (1/100:ℝ)*nine T.f v i ^ 2 +
        1/(1000*(2^20:ℝ))*nine T.f w y ^ 2 + joint T s.z s.price i v := by
  by_cases hp : 1 ≤ joint T s.z s.price i v
  · have h₁ : nine T.f (K*w) j ^ 2 ≤ 1 :=
      pow_le_one₀ (nine_nonneg ..) (flat_one T.mono ..)
    refine ⟨(j-4)*K,mem_bar.mpr ⟨le_rfl,Nat.lt_add_of_pos_right
      (Nat.mul_pos (by decide) K_pos)⟩,?_⟩
    exact (h₁.trans hp).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨hsmall,hlarge⟩ := s.small_cost T hi hM (lt_of_not_ge hp)
  have hflat := s.coarse hn hbig hfine hlarge
  rw [shift_eq hi] at hflat
  obtain ⟨R,hc⟩ := s.smooth hn hsample hflat hsmall
  obtain ⟨y,hy,hh⟩ := improved hw ((offset_ge _).trans hi) hj hv (hflat.trans s.small) hc
  exact ⟨y,hy,hh.trans (add_le_add le_rfl (s.ordinary T hi hM))⟩

theorem enough (ht : T.On P C) (hb : LineBound P B)
    (hδ : 1/s.δ ≤ A) (hn : A*(B+1)*T.N ≤ n) (hv : a+n ≤ T.M) :
    T.Fine a n s.δ := by
  apply ht.fine hb hv
  have hA : 1 ≤ s.δ*A := by
    rw [mul_comm]
    exact (div_le_iff₀ s.delta).mp hδ
  have hh : (A:ℝ)*(B+1)*T.N ≤ n := by exact_mod_cast hn
  have he := mul_le_mul_of_nonneg_left hh s.delta.le
  have hl := mul_le_mul_of_nonneg_right hA (show 0 ≤ ((B:ℝ)+1)*T.N by positivity)
  linarith only [hl,he,Nat.cast_nonneg (α:=ℝ) T.N]

theorem improves {U : ℝ} (s' : Scheme (densityCap U))
    (ht : T.On P C) (hb : LineBound P B) (hU : 0 ≤ U)
    (hA : 0 < A) (hn : s'.size ≤ A) (hδ : 1/s'.δ ≤ A) (hbase : A*(B+1)*T.N ≤ b) :
    Improves T.M b 32 20 (offset s'.z) (T.typical P U) T.f (joint T s'.z s'.price) := by
  have h₁ : A ≤ b := (Nat.le_mul_of_pos_right A (by omega : 0 < B+1)).trans
    ((Nat.le_mul_of_pos_right _ T.N_pos).trans hbase)
  have h₂ : T.N ≤ b := (Nat.le_mul_of_pos_left _ (by positivity : 0 < A*(B+1))).trans hbase
  intro w i u v hw hi hM hg j hj
  have hw' := T.N_pos.trans_le (h₂.trans hw)
  have hv : v=L*(K*w) := rfl
  have h₃ : b ≤ 9*v := hw.trans ((Nat.le_mul_of_pos_left _ K_pos).trans
    ((Nat.le_mul_of_pos_left _ L_pos).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 9))))
  have h₄ : b ≤ (2*s'.z+1)*(9*v) := h₃.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsmall := ht.sample hU (inner_valid hi hM) (h₂.trans h₃) hg
  have hbig := ht.sample hU (outer_valid hi hM) (h₂.trans h₄) (outer_hit hi hg)
  have hfine := s'.enough ht hb hδ (hbase.trans h₄) (outer_valid hi hM)
  exact s'.step hw' hi hv hM (hn.trans (h₁.trans h₃)) hsmall hbig hfine hj

end Scheme

end Smooth

end Directions.BandGap.Lift.Polar
