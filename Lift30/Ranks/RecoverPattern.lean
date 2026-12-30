module

public import Lift30.Ranks.RecoverVisits

/-! # Two complementary paths in every sufficiently large drift window -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Recover

variable {d : Diagram} {v : ℤ → ℝ} {i k p q a b c f j : ℤ}
  {n : ℕ} {ε x y z w : ℝ}

structure Placed (d : Diagram) (v : ℤ → ℝ) (j : ℤ) (n : ℕ)
    (ε : ℝ) (p : ℤ) (x y : ℝ) (i : ℤ) : Prop where
  drift : |v i-v p| ≤ ε
  start : |(i:ℝ)-x*n| ≤ ε*n
  finish : |(d.rank j i:ℝ)-y*n| ≤ 2*ε*n

theorem placed (h : Windows d v v) (hx : ε < x) (hε : 0 < ε) (p : ℤ)
    (t : ℕ → ℤ) (ht : ∀ n, (t n).natAbs = n)
    (hy : ∀ n : ℕ, x*n+(t n:ℝ)*v p = y*n) :
    ∀ᶠ n : ℕ in atTop, ∃ i, Placed d v (t n) n ε p x y i := by
  obtain ⟨N,hN,_⟩ := h p ε hε
  filter_upwards [hN (x-ε) (x+ε) (by linarith) (by linarith),
    eventually_ge_atTop N] with n hn hN'
  obtain ⟨i,hl,hr,hi⟩ := hn
  have he := hi.2 (t n) (by rw [ht]; exact hN')
  have hu : |(t n:ℝ)| = n := by
    exact_mod_cast (show |t n| = (n:ℤ) by rw [← Int.natCast_natAbs,ht])
  rw [hu,abs_le] at he
  exact ⟨i,hi.1,abs_le.mpr (by constructor <;> linarith only [hl,hr]),
    abs_le.mpr (by constructor <;> linarith only [hl,hr,he,hy n])⟩

theorem Placed.speed_lt (h : Placed d v j n ε p x y i) (g : Placed d v j n ε q z w k)
    (he : v p+2*ε < v q) : v i < v k := by
  linarith only [abs_le.mp h.drift,abs_le.mp g.drift,he]

theorem Placed.start_lt (h : Placed d v j n ε p x y i) (g : Placed d v j n ε q z w k)
    (hn : 0 < n) (he : x+2*ε < z) : i < k := by
  have hh : (i:ℝ) < k := by
    linarith only [abs_le.mp h.start,abs_le.mp g.start,
      mul_lt_mul_of_pos_right he (show (0:ℝ) < n by exact_mod_cast hn)]
  exact_mod_cast hh

theorem Placed.finish_lt (h : Placed d v j n ε p x y i) (g : Placed d v j n ε q z w k)
    (hn : 0 < n) (he : y+4*ε < w) : d.rank j i < d.rank j k := by
  have hh : (d.rank j i:ℝ) < d.rank j k := by
    linarith only [abs_le.mp h.finish,abs_le.mp g.finish,
      mul_lt_mul_of_pos_right he (show (0:ℝ) < n by exact_mod_cast hn)]
  exact_mod_cast hh

structure Four (v : ℤ → ℝ) (a b c f : ℤ) (ε : ℝ) : Prop where
  pos : 0 < ε
  first : v a+30*ε < v b
  second : v b+30*ε < v c
  third : v c+30*ε < v f

theorem Between.four (h : Between v) (hi : Injective v) :
    ∃ a b c f ε, Four v a b c f ε := by
  have hu : ∃ a f, v a < v f := by
    rcases lt_or_gt_of_ne (hi.ne (show (0:ℤ) ≠ 1 by decide)) with hh|hh
    · exact ⟨_,_,hh⟩
    exact ⟨_,_,hh⟩
  obtain ⟨a,f,haf⟩ := hu
  obtain ⟨b,hab,hbf⟩ := h haf
  obtain ⟨c,hbc,hcf⟩ := h hbf
  let m := min (v b-v a) (min (v c-v b) (v f-v c))
  have hm : 0 < m := lt_min (sub_pos.mpr hab) (lt_min (sub_pos.mpr hbc) (sub_pos.mpr hcf))
  have hm₁ : m ≤ v b-v a := min_le_left ..
  have hm₂ : m ≤ v c-v b := (min_le_right ..).trans (min_le_left ..)
  have hm₃ : m ≤ v f-v c := (min_le_right ..).trans (min_le_right ..)
  exact ⟨a,b,c,f,m/40,by constructor <;> linarith⟩

variable (h : Four v a b c f ε) (hs : Windows d v v)
  (hv : ∀ i, |v i| ≤ 1) (hi : ∀ i, d.rank 0 i = i) (hd : d.Drifts v)

include h hs hv hi hd

theorem Four.forward :
    ∀ᶠ n : ℕ in atTop, ∃ a b c f, Path d v 0 (n-1) a b c f ∧ (n:ℤ)-1 < d.hit a f := by
  have he := h.pos
  have hw (p : ℤ) (r : ℝ) (hr : 1 ≤ r) :
      ∀ᶠ n : ℕ in atTop, ∃ i, Placed d v n n ε p (2+r*ε-v p) (2+r*ε) i :=
    placed hs (by nlinarith [(abs_le.mp (hv p)).2]) he p (fun n => (n:ℤ))
      (fun n => by simp) (fun n => by push_cast; ring)
  filter_upwards [hw a 15 (by norm_num),hw b 5 (by norm_num),hw c 20 (by norm_num),
    hw f 10 (by norm_num),eventually_gt_atTop 0] with n ha hb hc hf hn
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hc
  obtain ⟨D,hD⟩ := hf
  have H₁ := hA.speed_lt hB (by linarith [h.first])
  have H₂ := hB.speed_lt hC (by linarith [h.second])
  have H₃ := hC.speed_lt hD (by linarith [h.third])
  have hs₁ := hB.start_lt hA hn (by linarith [h.first])
  have hs₂ := hC.start_lt hB hn (by linarith [h.second])
  have hs₃ := hD.start_lt hC hn (by linarith [h.third])
  have ht₁ := hB.finish_lt hD hn (by linarith)
  have ht₂ := hD.finish_lt hA hn (by linarith)
  have ht₃ := hA.finish_lt hC hn (by linarith)
  have ht := hd.future ht₂ ((H₁.trans H₂).trans H₃)
  rw [d.hit_symm (ne_of_apply_ne _ ht₂.ne)] at ht
  refine ⟨A,B,C,D,⟨H₁,H₂,H₃,?_,?_,?_⟩,by omega⟩
  · have hh := hd.past ht₃ (H₁.trans H₂)
    have hu := hd.future (l:=0) (x:=C) (y:=A) (by rw [hi,hi]; omega) (H₁.trans H₂)
    rw [d.hit_symm (by omega : C ≠ A)] at hu
    omega
  · have hh := hd.past ((ht₁.trans ht₂).trans ht₃) H₂
    have hu := hd.future (l:=0) (x:=C) (y:=B) (by rw [hi,hi]; omega) H₂
    rw [d.hit_symm (by omega : C ≠ B)] at hu
    omega
  have hh := hd.past ht₁ (H₂.trans H₃)
  have hu := hd.future (l:=0) (x:=D) (y:=B) (by rw [hi,hi]; omega) (H₂.trans H₃)
  rw [d.hit_symm (by omega : D ≠ B)] at hu
  omega

theorem Four.backward :
    ∀ᶠ n : ℕ in atTop, ∃ a b c f, Path d v (-(n:ℤ)) (-1) a b c f ∧ d.hit a f < -(n:ℤ) := by
  have he := h.pos
  have hw (p : ℤ) (r : ℝ) (hr : 1 ≤ r) :
      ∀ᶠ n : ℕ in atTop, ∃ i, Placed d v (-n) n ε p (2+r*ε+v p) (2+r*ε) i :=
    placed hs (by nlinarith [(abs_le.mp (hv p)).1]) he p (fun n => -(n:ℤ))
      (fun n => by simp) (fun n => by push_cast; ring)
  filter_upwards [hw a 10 (by norm_num),hw b 20 (by norm_num),hw c 5 (by norm_num),
    hw f 15 (by norm_num),eventually_gt_atTop 0] with n ha hb hc hf hn
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hc
  obtain ⟨D,hD⟩ := hf
  have H₁ := hA.speed_lt hB (by linarith [h.first])
  have H₂ := hB.speed_lt hC (by linarith [h.second])
  have H₃ := hC.speed_lt hD (by linarith [h.third])
  have hs₁ := hA.start_lt hB hn (by linarith [h.first])
  have hs₂ := hB.start_lt hC hn (by linarith [h.second])
  have hs₃ := hC.start_lt hD hn (by linarith [h.third])
  have ht₁ := hC.finish_lt hA hn (by linarith)
  have ht₂ := hA.finish_lt hD hn (by linarith)
  have ht₃ := hD.finish_lt hB hn (by linarith)
  refine ⟨A,B,C,D,⟨H₁,H₂,H₃,?_,?_,?_⟩,hd.past ht₂ ((H₁.trans H₂).trans H₃)⟩
  · have hh := hd.future ht₁ (H₁.trans H₂)
    have hu := hd.past (l:=0) (x:=A) (y:=C) (by rw [hi,hi]; omega) (H₁.trans H₂)
    rw [d.hit_symm (by omega : C ≠ A)] at hh
    omega
  · have hh := hd.future ((ht₁.trans ht₂).trans ht₃) H₂
    have hu := hd.past (l:=0) (x:=B) (y:=C) (by rw [hi,hi]; omega) H₂
    rw [d.hit_symm (by omega : C ≠ B)] at hh
    omega
  have hh := hd.future ht₃ (H₂.trans H₃)
  have hu := hd.past (l:=0) (x:=B) (y:=D) (by rw [hi,hi]; omega) (H₂.trans H₃)
  rw [d.hit_symm (by omega : D ≠ B)] at hh
  omega

end Directions.BandGap.Lift.Rank.Recover
