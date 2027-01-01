/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareChord

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# A finite maximal estimate by stopping at the first exit
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ} {m : ℝ}


def passes (M b r s : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  ∀ t ∈ Icc r s, let v := 2^t*b
    inside M v (x/v) ∧ nine f v (x/v) < 1/100

def profile (M b r s : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  ∑ t ∈ Icc r s, paint M G f (2^t*b) x

def lossAt (b r s : ℕ) (E : Finset ℕ) (f : ℕ → ℝ) (m : ℝ) (x : ℕ) :=
  x ∈ E ∧ ∃ t ∈ Icc r s, let v := 2^t*b
    1/2 ≤ |dev f m v (x/v)|

theorem profile_nonneg (M b r s : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) :
    0 ≤ profile M b r s G f x :=
  sum_nonneg fun _ _ => paint_nonneg ..

theorem cell_paint {a : ℕ} (hv : 0 < v)
    (ha : a ∈ bar (i*v) v) (hag : a ∈ G) (hs : inside M v (a/v)) :
    ∑ x ∈ bar (i*v) v, paint M G f v x = v*nine f v i^2 := by
  have h₁ := (cell_iff hv).mp ha
  have h₂ := near_of_mem hag hv
  rw [h₁] at hs h₂
  have h₃ : (i+1)*v ≤ M := (Nat.mul_le_mul_right v (by omega : i+1 ≤ i+5)).trans hs.2
  have he (x : ℕ) (hx : x ∈ bar (i*v) v) : paint M G f v x = nine f v i^2 := by
    rw [paint,(cell_iff hv).mp hx,ite_eq_left ⟨h₃,h₂⟩]
  rw [sum_congr rfl he,sum_const,bar_size,nsmul_eq_mul]

theorem exits_of_large (b r s : ℕ) (E : Finset ℕ) (f : ℕ → ℝ) (m : ℝ)
    (h : 1/2 ≤ |dev f m v i|) :
    hits (lossAt b r s E f m) (i*v) v ≤ 4*v*dev f m v i^2 := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h 2
  rw [sq_abs] at h₁
  exact (hits_upper ..).trans (by
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) v)])

theorem earlier_exit (hv : 0 < v) (h : v=2^s*b) (hx : x ∈ bar (i*v) v)
    (he : |dev f m v i| < 1/2) (hl : lossAt b r s E f m x) :
    x ∈ E ∧ ∃ t, r ≤ t ∧ t < s ∧ 1/2 ≤ |dev f m (2^t*b) (x/(2^t*b))| := by
  obtain ⟨hx',t,ht,hz⟩ := hl
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ht
  refine ⟨hx',t,h₁,h₂.lt_of_ne ?_,hz⟩
  intro hh
  subst t
  dsimp only at hz
  rw [←h,(cell_iff hv).mp hx] at hz
  exact he.not_ge hz

theorem smaller_hits (hv : 0 < v) (h : v=2^(s+1)*b)
    (he : |dev f m v i| < 1/2) :
    hits (lossAt b r (s+1) E f m) (i*v) v ≤ hits (lossAt b r s E f m) (i*v) v := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,hz⟩ := mem_filter.mp hx
  obtain ⟨ha,t,ht,ht',he'⟩ := earlier_exit hv h hx he hz
  exact mem_filter.mpr ⟨hx,ha,t,mem_Icc.mpr ⟨ht,by omega⟩,he'⟩

theorem profile_split {a : ℕ} (hv : 0 < v) (h : v=2^(s+1)*b) (hr : r ≤ s+1)
    (ha : a ∈ bar (i*v) v) (hag : a ∈ G) (hs : inside M v (a/v)) :
    (∑ x ∈ bar (i*v) v, profile M b r (s+1) G f x) =
      (∑ x ∈ bar (i*v) v, profile M b r s G f x) + v*nine f v i^2 := by
  simp only [profile,sum_Icc_succ_top hr,←h,sum_add_distrib]
  rw [cell_paint hv ha hag hs]

theorem stopped (hf : Monotone f) (hb : 0 < b) (hm : 0 < m) (hE : E ⊆ G)
    (hc : ∀ x ∈ E, passes M b r s f x) (h : v=2^s*b) (i : ℕ) :
    hits (lossAt b r s E f m) (i*v) v ≤
      4*v*dev f m v i^2 + 82944*∑ x ∈ bar (i*v) v, profile M b r s G f x := by
  induction s using Nat.strong_induction_on generalizing i v with
  | ind s ih =>
    have hv : 0 < v := by rw [h];positivity
    have hp : 0 ≤ ∑ x ∈ bar (i*v) v, profile M b r s G f x :=
      sum_nonneg fun _ _ => profile_nonneg ..
    by_cases he : 1/2 ≤ |dev f m v i|
    · exact (exits_of_large _ _ _ _ _ _ he).trans (le_add_of_nonneg_right (by positivity))
    have hsmall := lt_of_not_ge he
    by_cases hex : ((bar (i*v) v).filter (lossAt b r s E f m)).Nonempty
    · obtain ⟨a,hmem⟩ := hex
      obtain ⟨ha,hl⟩ := mem_filter.mp hmem
      obtain ⟨haE,t,ht,ht',_⟩ := earlier_exit hv h ha hsmall hl
      obtain _|s := s
      · omega
      have hs : r ≤ s+1 := by omega
      have ha' := hc a haE (s+1) (mem_Icc.mpr ⟨hs,le_rfl⟩)
      dsimp only at ha'
      rw [←h] at ha'
      have hz := profile_split (f:=f) hv h hs ha (hE haE) ha'.1
      rw [(cell_iff hv).mp ha] at ha'
      let u := 2^s*b
      have hu : 0 < u := by unfold u; positivity
      have hv' : v = 2*u := by rw [h,pow_succ',mul_assoc]
      have hpass (x : ℕ) (hx : x ∈ E) : passes M b r s f x :=
        fun t ht => hc x hx t (mem_Icc.mpr
          ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2.trans (Nat.le_succ s)⟩)
      have hleft := ih s (Nat.lt_succ_self _) hpass (show u=2^s*b from rfl) (2*i)
      have hright := ih s (Nat.lt_succ_self _) hpass (show u=2^s*b from rfl) (2*i+1)
      refine (smaller_hits hv h hsmall).trans ?_
      rw [hz,hv']
      rw [hv'] at ha' hsmall
      have hdev := dev_step hf hu ha'.1.1 ha'.2 hm hsmall
      have hh : i*(2*u)=2*i*u := by ring
      have hh' : 2*i*u+u=(2*i+1)*u := by ring
      rw [hh,show 2*u=u+u by omega,hits_join,bar_join,sum_union (bar_disjoint ..),hh',←two_mul u]
      push_cast
      linarith only [hleft,hright,mul_le_mul_of_nonneg_left hdev
        (Nat.cast_nonneg (α:=ℝ) u)]
    rw [hits,not_nonempty_iff_eq_empty.mp hex,card_empty,Nat.cast_zero]
    positivity

end Directions.BandGap.Lift.Polar
